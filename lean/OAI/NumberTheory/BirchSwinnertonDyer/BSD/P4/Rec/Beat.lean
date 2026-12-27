module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rec.Weave
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Paired.Step

/-! # Mixing source and target paired lanes -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits
open Category Preadditive


namespace BSD.P4.Rec
open P3.Paired

/-- The tag connecting a source side to a target side in the next term. -/
@[instance_reducible] def Rest.tag : Rest → Rest → Tag
| .echo, .echo => .a
| .echo, .new  => .b
| .new,  .echo => .p
| .new,  .new  => .c

theorem Rest.tag_dst (b c : Rest) (i : ℤ) :
    (b.tag c).dst (b.idx i) = c.idx (i+1) := by
  cases b <;> cases c <;> simp [tag]

variable {C : Type*} [Category C] [Preadditive C]
  {D : Type*} [Category D] [Preadditive D]

namespace Slots

variable (X Y : Slots C) {T : C}
variable (i j : ℤ)

def output (w : ∀ c : Rest, T ⟶ Y.lane (c.idx j)) : T ⟶ Y.term j :=
  (Y.sum j).lift (w .echo) (w .new)

@[reassoc (attr := simp)] lemma output_tap (w : ∀ c : Rest, T ⟶ Y.lane (c.idx j)) (c : Rest) :
    Y.output j w ≫ Y.tap c j = w c := by
  cases c <;> simp [output,tap]

lemma cell_ext {u v : X.term i ⟶ Y.term j}
    (h : ∀ b c, X.feed b i ≫ u ≫ Y.tap c j = X.feed b i ≫ v ≫ Y.tap c j) :
    u = v :=
  X.feed_ext _ (fun b => Y.tap_ext _ fun c => by rw [assoc, assoc, h])

variable {X Y} in
@[reassoc]
lemma cast_naturality (f : ∀ n, X.lane n ⟶ Y.lane n) (h : i = j) :
    eqToHom (congrArg X.lane h) ≫ f j = f i ≫ eqToHom (congrArg Y.lane h) := by
  subst h; simp

-- Rebind i after all main parameters.
section

variable (d : StepBlocks X.lane Y.lane) (k : ℤ)

/-- Mixed differential from blocks. -/
def beat : X.term k ⟶ Y.term (k+1) :=
  Y.output (k+1) fun c => X.input k fun b =>
    d (b.tag c) (b.idx k) ≫ eqToHom (congrArg Y.lane (b.tag_dst c k))

@[reassoc] lemma beat_cell (b c : Rest) :
    X.feed b k ≫ X.beat Y d k ≫ Y.tap c (k+1) =
    d (b.tag c) (b.idx k) ≫ eqToHom (congrArg Y.lane (b.tag_dst c k)) := by
  rw [beat, output_tap, feed_input]

lemma beat_d (x : Blocks X.lane) (l : ℤ) :
    X.beat X x.get l = x.d X.sum l := rfl

lemma beat_zero : X.beat Y 0 k = 0 := by
  apply cell_ext
  intro b c
  rw [beat_cell,zero_comp,comp_zero]; exact zero_comp

lemma beat_add (e : StepBlocks X.lane Y.lane) :
    X.beat Y (d+e) k = X.beat Y d k + X.beat Y e k := by
  apply cell_ext
  intro b c
  rw [add_comp,comp_add,beat_cell,beat_cell,beat_cell,←add_comp]; rfl

lemma beat_sub (e : StepBlocks X.lane Y.lane) :
    X.beat Y (d-e) k = X.beat Y d k - X.beat Y e k := by
  apply cell_ext
  intro b c
  rw [sub_comp,comp_sub,beat_cell,beat_cell,beat_cell,←sub_comp]; rfl

lemma map_beat (F : C ⥤ D) [F.Additive] :
    F.map (X.beat Y d k) =
    (X.image F).beat (Y.image F) (fun t n => F.map (d t n)) k := by
  refine cell_ext (X.image F) (Y.image F) k (k+1) ?_
  intro b c
  rw [beat_cell, ← map_feed, ← map_tap, ← Functor.map_comp, ← Functor.map_comp,
    beat_cell, Functor.map_comp, eqToHom_map]

variable (Z : Slots C)

@[reassoc] lemma beat_dia (g : ∀ n, Y.lane n ⟶ Z.lane n) :
    X.beat Y d k ≫ Y.dia Z g _ =
      X.beat Z (fun t n => d t n ≫ g _) k := by
  apply cell_ext
  intro b c
  rw [assoc, dia_tap, beat_cell_assoc, beat_cell, cast_naturality, assoc]
  exact b.tag_dst c k

@[reassoc] lemma dia_beat (f : ∀ n, Z.lane n ⟶ X.lane n) :
    Z.dia X f _ ≫ X.beat Y d k =
      Z.beat Y (fun t n => f n ≫ d t n) k := by
  apply cell_ext
  intro b c
  rw [assoc, feed_dia_assoc, beat_cell, beat_cell, assoc]

lemma beat_congr {d e : StepBlocks X.lane Y.lane}
    (h : ∀ t n, d t n = e t n) :
    X.beat Y d k = X.beat Y e k :=
  congrArg (X.beat Y · k) (funext fun t => funext (h t))

end

variable {X Y} {Z W : Slots C}

@[reassoc] lemma beat_square
    (d : StepBlocks X.lane Y.lane) (e : StepBlocks Z.lane W.lane)
    (f : ∀ n, X.lane n ⟶ Z.lane n) (g : ∀ n, Y.lane n ⟶ W.lane n)
    (h : ∀ t n, d t n ≫ g _ = f n ≫ e t n) (k : ℤ) :
    X.beat Y d k ≫ Y.dia W g (k+1) =
    X.dia Z f k ≫ Z.beat W e k := by
  rw [beat_dia,dia_beat]
  exact beat_congr _ _ _ h

/-- Injectivity of the whole family of beat matrices. -/
lemma of_beat {d e : StepBlocks X.lane Y.lane}
    (h : ∀ k, X.beat Y d k = X.beat Y e k) (t n) :
    d t n = e t n := by
  have k (b c : Rest) (i) : d (b.tag c) (b.idx i) = e (b.tag c) (b.idx i) := by
    rw [← cancel_mono (eqToHom (congrArg Y.lane (b.tag_dst c i))),
      ←beat_cell, ←beat_cell,h]
  cases t
  · rw [← add_sub_cancel_right n 1]; exact k .echo .echo _
  · rw [← add_sub_cancel_right n 1]; exact k .echo .new _
  · exact k .new .new _
  · exact k .new .echo _

lemma of_beat_square
    {d : StepBlocks X.lane Y.lane} {e : StepBlocks Z.lane W.lane}
    {f : ∀ n, X.lane n ⟶ Z.lane n} {g : ∀ n, Y.lane n ⟶ W.lane n}
    (h : ∀ k, X.beat Y d k ≫ Y.dia W g (k+1) =
      X.dia Z f k ≫ Z.beat W e k) (t n) :
    d t n ≫ g _ = f n ≫ e t n :=
  of_beat (X:=X) (Y:=W) (d:=fun t n => d t n ≫ g _) (e:=fun t n => f n ≫ e t n)
    (fun k => by rw [←beat_dia,←dia_beat]; exact h k) t n

end Slots
end BSD.P4.Rec

/-! ## Costs -/

namespace BSD.P4.Rec

open P3.Paired Depth _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {C : Type*} [Category C] [Preadditive C] [RankCat C] [IntegralCat C]
  {T : TameSys C} {r : Regime}
variable [T.Law] [T.RankComplete] [T.integral.RankComplete]
variable {X Y : Slots (RCat T r)} {d : StepBlocks X.lane Y.lane}

lemma beat_eq {E : Type*} [Category E] [Preadditive E] (A B : Slots E)
    (z : StepBlocks A.lane B.lane) (i : ℤ) :
    let w (b c : Rest) := z (b.tag c) (b.idx i) ≫ eqToHom (congrArg B.lane (b.tag_dst c i))
    (A.sum i).fixed.bin.mat (B.sum (i+1)).fixed.bin
      (w .echo .echo) (w .new .echo) (w .echo .new) (w .new .new) = A.beat B z i := rfl

lemma IntSlots.beat (hx : IntSlots X) (hy : IntSlots Y) (p : ∀ t n, Whole (d t n)) (i) :
    Whole (X.beat Y d i) :=
  let k (b c : Rest) :
      Whole (d (b.tag c) (b.idx i) ≫ eqToHom (congrArg Y.lane (b.tag_dst c i))) :=
    (p _ _).comp (.cast (p _ _).target _)
  ((hx.sum _).mat (hy.sum _) (k .echo .echo) (k .new .echo)
    (k .echo .new) (k .new .new)).congr (beat_eq X Y d i)

lemma EasySlots.beat {a} (hx : EasySlots X) (hy : EasySlots Y)
    (p : ∀ t, ChargedLo a (d t)) :
    ChargedLo a (X.beat Y d) :=
  let k (b c : Rest) :
      ChargedLo a (fun i => d (b.tag c) (b.idx i) ≫ eqToHom (congrArg Y.lane (b.tag_dst c i))) :=
    let h := (p (b.tag c)).rest b
    h.then0 (.cast h.target _)
  (hx.sum.mat (hy.sum.reindex _ (poly_plus 1)) (k .echo .echo) (k .new .echo)
    (k .echo .new) (k .new .new)).congr (beat_eq X Y d)

/-- Cost of looking up a target by tag. -/
lemma poly_tag (t : Tag) : Poly intParam (fun i => intParam (t.dst i)) := by
  cases t
  · exact poly_plus 1
  · have e : ∀ i : ℤ, Tag.b.dst i = i + 2 := by intro i; exact add_assoc ..
    simp_rw [e]; exact poly_plus _
  · exact poly_plus 1
  · exact .refl _

end BSD.P4.Rec

end OAI.NumberTheory.BirchSwinnertonDyer
