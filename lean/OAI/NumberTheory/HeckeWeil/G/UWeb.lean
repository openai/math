module
public import OAI.NumberTheory.HeckeWeil.G.UFrame
public import OAI.NumberTheory.HeckeWeil.G.Latitude
public import OAI.NumberTheory.HeckeWeil.AR.Ultra

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.G

/-!
# Ultralimit webs

Use `Ultra.web U W`. Points are just `UL` points; use `UL.Lim`.
-/

open OAI.NumberTheory.Transcendence.Schanuel.CAT UL
open OAI.NumberTheory.HeckeWeil.AR Filter

lemma _root_.OAI.NumberTheory.Transcendence.Schanuel.CAT.UL.Lim.eq_of_ae
    {ι : Type*} {U : Ultrafilter ι} {X : ι → Type*} [∀ i, MetricSpace (X i)]
    {o x y : ∀ i, X i} {a b : UL U o}
    (hx : Lim x a) (hy : Lim y b) (h : ∀ᶠ i in U, x i = y i) : a = b :=
  (hx.congr h).unique hy

namespace Ultra

variable {ι : Type 1} {U : Ultrafilter ι} {F : ι → Frame}
variable {W : ∀ i, Web (F i)} {A B : frame U F}

/-- Total map from gates on a patch (zero outside). -/
def move (p : Patch U) (g : Sections p A B) (i : ι) (x : W i (A i)) : W i (B i) := by
  classical
  exact if h : p i then g i h ▷ᵍ x else 0

lemma move_on {p : Patch U} (g : Sections p A B) {i} (hi : p i) (x : W i (A i)) :
    move p g i x = g i hi ▷ᵍ x := by simp [move, hi]

namespace Aux

abbrev Pt (W : ∀ i, Web (F i)) (A : frame U F) := AR.Ultra U fun i => W i (A i)

variable {x : ∀ i, W i (A i)} {a : Pt W A} {y : ∀ i, W i (B i)} {b : Pt W B}

lemma lim_move (hx : Lim x a) (p : Patch U) (g : Sections p A B) :
    Lim (fun i => move p g i (x i)) (UL.map 0 (move p g) a) := by
  refine hx.map_one _ ⟨0, p.often.mono fun i hi => ?_⟩ (p.often.mono fun i hi x y => ?_)
  · dsimp only [Pi.zero_apply]; rw [move_on g hi, (W i).act_zero, dist_self]
  · rw [move_on g hi, move_on g hi, Web.dist_act]

def act : (A ⟶ᵍ B) → Pt W A → Pt W B :=
  Quotient.lift (fun pg => UL.map 0 (move pg.1 pg.2)) (by
    rintro ⟨p, g⟩ ⟨q, k⟩ (h : ∀ᶠ i in U, ∀ s t, g i s = k i t)
    funext a
    refine (lim_move a.lim_rep p g).eq_of_ae (lim_move a.lim_rep q k) ?_
    filter_upwards [h, p.often, q.often] with i e s t
    rw [move_on g s, move_on k t, e s t])

lemma lm (hx : Lim x a) (p : Patch U) (g : Sections p A B) :
    Lim (fun i => move p g i (x i)) (act (gate p g) a) :=
  lim_move hx p g

lemma la (hx : Lim x a) (g : ∀ i, A i ⟶ᵍ B i) :
    Lim (fun i => g i ▷ᵍ x i) (act (total U g) a) :=
  (lm hx ⊤ (fun i _ => g i)).congr (Eventually.of_forall fun _ => move_on _ trivial _)

def ten : Pt W A → Pt W B → Pt W (A ▣ B) :=
  UL.map₂ _ fun _ x y => x ⊗ᵍ y

lemma ltensor (hx : Lim x a) (hy : Lim y b) :
    Lim (fun i => x i ⊗ᵍ y i) (ten a b) := by
  refine hx.map₂ hy _ ⟨0, Eventually.of_forall fun i => ?_⟩
    (Eventually.of_forall fun _ _ _ _ _ => Web.dist_ten_le ..)
  dsimp only [Pi.zero_apply]; erw [(W i).ten_zero, dist_self]

end Aux

open Aux

/-- Ultralimit web. -/
@[implicit_reducible] def web (U : Ultrafilter ι) (W : ∀ i, Web (F i)) :
    Web (frame U F) where
  Pt := Pt W
  act := act
  ten := ten
  act_id {A} a := (la a.lim_rep (fun i => (F i).id (A i))).eq a.lim_rep
    fun _ => Web.act_id ..
  act_seq g k a := by
    induction g, k using gate_cases₂
    rename_i p g k
    rw [seq_gate]
    refine (lm a.lim_rep p _).eq_of_ae (lm (lm a.lim_rep p g) p k) ?_
    filter_upwards [p.often] with i hi
    rw [move_on _ hi, move_on _ hi, move_on _ hi, Web.act_seq]
  act_par g k a b := by
    induction g, k using gate_cases₂
    rename_i p g k
    rw [par_gate]
    refine (lm (ltensor a.lim_rep b.lim_rep) p _).eq_of_ae
      (ltensor (lm a.lim_rep p g) (lm b.lim_rep p k)) ?_
    filter_upwards [p.often] with i hi
    erw [move_on _ hi, move_on _ hi, move_on _ hi, Web.act_par]
  act_swap a b := by
    rw [swap_total]
    exact (la (ltensor a.lim_rep b.lim_rep) _).eq
      (ltensor b.lim_rep a.lim_rep) fun _ => Web.act_swap ..
  act_assoc a b c := by
    rw [assoc_total]
    exact (la (ltensor (ltensor a.lim_rep b.lim_rep) c.lim_rep) _).eq
      (ltensor a.lim_rep (ltensor b.lim_rep c.lim_rep)) fun _ => Web.act_assoc ..
  act_unitor a := by
    rw [unitor_total]
    refine (la (ltensor a.lim_rep lim_zero) _).eq a.lim_rep ?_
    exact fun _ => Web.act_unitor ..
  act_zero g := by
    cases g using gate_cases
    rename_i p g
    refine (lm lim_zero p g).eq_of_ae lim_zero ?_
    filter_upwards [p.often] with i hi
    rw [move_on _ hi]
    exact (W i).act_zero _
  dist_act g a b := by
    cases g using gate_cases
    rename_i p g
    refine tendsto_nhds_unique_of_eventuallyEq ((lm a.lim_rep p g).dist (lm b.lim_rep p g))
      (a.lim_rep.dist b.lim_rep) ?_
    filter_upwards [p.often] with i hi
    rw [move_on _ hi, move_on _ hi, Web.dist_act]
  ten_zero A B := (ltensor lim_zero lim_zero).eq lim_zero fun i => (W i).ten_zero (A i) (B i)
  dist_ten_r a b c := unique_real ((ltensor a.lim_rep c.lim_rep).dist
    (ltensor b.lim_rep c.lim_rep)) (a.lim_rep.dist b.lim_rep) fun _ => Web.dist_ten_r ..

variable {x : ∀ i, W i (A i)} {y : ∀ i, W i (B i)}

section
variable {a : web U W A} {c : web U W B}

lemma _root_.OAI.NumberTheory.Transcendence.Schanuel.CAT.UL.Lim.gmove
    (hx : Lim x a) (p : Patch U) (g : Sections p A B) :
    Lim (fun i => move p g i (x i)) (gate p g ▷ᵍ a) :=
  lm hx p g

lemma _root_.OAI.NumberTheory.Transcendence.Schanuel.CAT.UL.Lim.gact
    (hx : Lim x a) (g : ∀ i, A i ⟶ᵍ B i) :
    Lim (fun i => g i ▷ᵍ x i) (total U g ▷ᵍ a) :=
  la hx g

lemma _root_.OAI.NumberTheory.Transcendence.Schanuel.CAT.UL.Lim.gten
    (hx : Lim x a) (hy : Lim y c) :
    Lim (fun i => x i ⊗ᵍ y i) (a ⊗ᵍ c) :=
  ltensor hx hy
end

lemma _root_.OAI.NumberTheory.Transcendence.Schanuel.CAT.UL.Lim.center
    {a : web U W A} (hx : Lim x a) (h : ∀ᶠ i in U, Center (x i)) :
    Center a :=
  tendsto_nhds_unique_of_eventuallyEq ((hx.gten hx).size.pow 2)
    ((hx.size.pow 2).const_mul 2) h

instance [Free U] [∀ i, CompleteCat (W i)] : CompleteCat (web U W) where
  comparison A := inferInstanceAs (Space (Pt W A))
  complete A := inferInstanceAs (CompleteSpace (Pt W A))

instance [Free U] [∀ i, Curved (W i)] : Curved (web U W) where
  ambient A := by
    choose X c f h using fun i => Curved.ambient (W := W i) (A i)
    let o := fun i => f i 0
    refine ⟨UL U o, inferInstance, UL.map o f, Isometry.of_dist_eq ?_⟩
    have hf (a : Pt W A) : Lim (fun i => f i (a.rep i)) (UL.map o f a) :=
      a.lim_rep.map_one f (Near.refl _) (Eventually.of_forall fun i _ _ => ((h i).dist_eq ..).le)
    intro a b
    exact unique_real ((hf a).dist (hf b)) (a.lim_rep.dist b.lim_rep) fun i => (h i).dist_eq ..

variable [∀ i, Lat (W i)]

instance {A : ∀ i, F i} : RateBound U (fun i => W i (A i)) :=
  ⟨⟨1, tendsto_const_nhds.congr (fun i => (Lat.rate_one (A i)).symm)⟩⟩

variable [Free U]

instance : Lat (web U W) where
  kit A := LatKit.of (Pt W A)
  rate_one A := UL.rate_eq (o := (0 : ∀ i, W i (A i))) (fun i => Lat.rate_one (A i))
  act_inf g a b := by
    cases g using gate_cases
    rename_i p g
    refine ((a.lim_rep.inf b.lim_rep).gmove p g).eq_of_ae
      ((a.lim_rep.gmove p g).inf (b.lim_rep.gmove p g)) ?_
    filter_upwards [p.often] with i hi
    rw [move_on _ hi, move_on _ hi, move_on _ hi, Lat.act_inf]
  act_shift g a s := by
    cases g using gate_cases
    rename_i p g
    refine ((a.lim_rep.shiftConst s).gmove p g).eq_of_ae
      ((a.lim_rep.gmove p g).shiftConst s) ?_
    filter_upwards [p.often] with i hi
    rw [move_on _ hi, move_on _ hi, Lat.act_shift]
  inf_ten a b c := ((a.lim_rep.inf b.lim_rep).gten c.lim_rep).eq
    ((a.lim_rep.gten c.lim_rep).inf (b.lim_rep.gten c.lim_rep)) fun _ => Lat.inf_ten ..
  sup_ten a b c := ((a.lim_rep.sup b.lim_rep).gten c.lim_rep).eq
    ((a.lim_rep.gten c.lim_rep).sup (b.lim_rep.gten c.lim_rep)) fun _ => Lat.sup_ten ..
  shift_ten a s b := ((a.lim_rep.shiftConst s).gten b.lim_rep).eq
    ((a.lim_rep.gten b.lim_rep).shiftConst s) fun _ => Lat.shift_ten ..

instance [∀ i, Conic (W i)] : Conic (web U W) where
  cone A := ConeKit.of (AR.Ultra U fun i => W i (A i))

lemma _root_.OAI.NumberTheory.Transcendence.Schanuel.CAT.UL.Lim.dev
    {a : web U W A} (hx : Lim x a) :
    Lim (fun i => dev (x i)) (dev a) :=
  hx.shift hx.len.neg

instance [∀ i, TrivialCenter (W i)] : TrivialCenter (web U W) where
  center {A} a ha := by
    have h : Center (dev a) := a.lim_rep.dev.center (Eventually.of_forall fun _ => center_dev _)
    simpa [dev, ha] using h

end OAI.NumberTheory.HeckeWeil.G.Ultra
