module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.WidenAssembly
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.GInv
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Reflection

@[expose] public section
noncomputable section

/-!
# Injection: Injectivity on a unary slice via shadow masks
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P2
open _root_.CategoryTheory CategoryTheory Limits Category Preadditive
open SharedCat

namespace Widen
open Log

-- uniform hypotheses on widening fields

open GreenDiagram Twist

section
variable {C : Type*} [Category* C] [Preadditive C]
variable {A B X Z U V : C}

private lemma split_sandwich (l : A ⟶ X) [IsSplitMono l]
    (k : B ⟶ X) (π : X ⟶ Z) [IsIso π] (s : X ⟶ U) (r : A ⟶ V) [IsSplitEpi r]
    (h : Rect.Ses k s) (t : V ⟶ U) (e : r ≫ t = l ≫ s)
    (f g : Z ⟶ Z) (lf : l ≫ π ≫ f = l ≫ π)
    (kg : k ≫ π ≫ g = k ≫ π) (sum : f + g = 𝟙 _) :
    IsSplitMono t := by
  have van : k ≫ π ≫ f = 0 := by
    apply add_right_cancel (b := k ≫ π ≫ g)
    rw [zero_add, ← comp_add, ← comp_add, sum, comp_id, kg]
  obtain ⟨m,hm⟩ := h.desc _ van
  exact .mk' ⟨m ≫ retraction (l ≫ π) ≫ r, by
    rw [← cancel_epi r, ← assoc, e, assoc, ← assoc s, hm,
      ← assoc, lf, ← assoc]; simp⟩

end

variable {A P : Type} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
variable [Mass P ℝ] [Apart P] [LatticeApart P] [Controls P] [ControlsMass P]
  [ControlsLattice P] [HasOrdinary P] [RefinesPole P]
variable {R : Type*} [Ring R] {L : Plot R} {M : Support A R}
variable {r : P} {hr : 0 ≤ mass r}
variable {J : Type*} {C : J → Type*} [∀ j, Category* (C j)]
  [∀ j, Abelian (C j)] [∀ j, Length (C j)]
variable {I ι : Type} [Finite I]
variable {S : Seed L M hr C}

namespace Port
variable (w : Port S I ι) {i j : I} {D E : w.twists}
variable {p q : Cut w.poles}

/-- Fixes the image of a decrease. -/
def Secures (X : w.green.Slice i p D) (s : Cut w.twists) (f : X.ob ⟶ X.ob) : Prop :=
  ∀ e, w.green.lower X.d s e ≫ X.π ≫ f = w.green.lower X.d s e ≫ X.π

/-- Occupies at most the length corresponding to a decrease. -/
def Cost (X : w.green.Slice i p D) (j : I) (ε : ι → ℝ) (s : Cut w.twists)
    (f : X.ob ⟶ X.ob) : Prop :=
  ∀ x a, rk ((w.sense x a).map f) ≤
    mass (p.val x) * ((D.width j x - (s.val.width j x - ε x)) * w.spectator D.width i j x)

lemma twins {ε : ι → ℝ} {s t : Cut w.twists} (h : w.HasTwin i j s t ε p)
    (X : w.green.Slice i p D) (l : (s+t).val.width j ≤ D.width j) :
    ∃ f g : X.ob ⟶ X.ob, w.Secures X s f ∧ w.Secures X t g ∧
      w.Cost X j ε s f ∧ w.Cost X j ε t g ∧
      w.Cost X j (fun x => 2*ε x) (s+t) (f + g - 𝟙 _) := by
  obtain ⟨f,g,k⟩ := h D X l
  refine ⟨f,g,fun e => w.sense_eq (fun x a => ?_),fun e => w.sense_eq (fun x a => ?_),
    fun x a => ?_,fun x a => ?_,fun x a => ?_⟩
  · simp only [Functor.map_comp]
    exact (k x a).first (e.eval x)
  · simp only [Functor.map_comp]
    exact (k x a).second (e.eval x)
  · simpa only [coe_evalDrop, coe_evalCut, eval_width] using! (k x a).left
  · simpa only [coe_evalDrop, coe_evalCut, eval_width] using! (k x a).right
  · rw [Functor.map_sub,Functor.map_add,(w.sense x a).map_id]
    simpa only [← evalDrop_add, coe_evalDrop, coe_evalCut, eval_width] using! (k x a).mixed

/-- Negligibility of the cost error. -/
def Margin (i j : I) (ε : ι → ℝ) (t : Ctrl w.u ℝ) (v : I → Ctrl w.u ℝ) : Prop :=
  w.Small (fun x => ε x * (t x * w.spectator v i j x))

lemma margin_eps (i j : I) (t : Ctrl w.u ℝ) (v : I → Ctrl w.u ℝ) :
    ∀ᶠ n in Filter.atTop, w.Margin i j (w.eps n) t v :=
  w.small_eps (t.expLin.mul (w.spect_bound ..))

variable {w} {ε : ι → ℝ}

lemma Margin.double {t : Ctrl w.u ℝ} {v : I → Ctrl w.u ℝ}
    (m : w.Margin i j ε t v) :
    w.Margin i j (fun x => 2 * ε x) t v := by
  simpa only [Margin,mul_assoc] using Small.double m

lemma Cost.Q_zero {X : w.green.Slice i p D} {s : Cut w.twists} {f : X.ob ⟶ X.ob}
    (h : w.Cost X j ε s f) (e : s.val.width j = D.width j)
    (m : w.Margin i j ε (mass p.val) D.width) :
    w.Q.map f = 0 := by
  apply w.Q_map_zero_of_rk f m
  intro x a
  apply (h x a).trans
  rw [e]
  simp
  exact le_of_eq (by ring)

variable (w) {s : Cut w.seams}

private lemma critical_near (ij : i ≠ j) (hs : s.val ∈ nulls w.seams)
    (X : w.green.Slice j q E) (Y : w.green.Slice j q D)
    (l : E ≤ D) (d : E + Twist.pair i j s.val = D)
    (hw : mass q.val = E.width j) :
    IsSplitMono (w.Q.map (X.up Y l)) := by
  have e : E = D - (seamCut i j s).val := eq_sub_of_add_eq d
  have wid : (seamCut i j s + unaryCut (P := w.poles) j q).val.width j = D.width j := by
    simp [← d, hw, add_comm]
  obtain ⟨n,m⟩ := (w.margin_eps i j (D.width i) D.width).exists
  obtain ⟨p,u,k⟩ := exists_twin ij (w.eps_pos n) (w.eps_inv n) (Y.d.nn i) (.seam hs q)
  let Z := Binary.slice w.binary Y.d i p u.le
  have := w.π_iso Z u
  obtain ⟨f,g,lf,kg,_,_,h⟩ := w.twins k Z wid.le
  subst e
  refine split_sandwich (w.Q.map (w.green.inc X.d Y.d l)) _ (w.Q.map Z.π)
    (w.Q.map Y.π) (w.Q.map X.π) (Y.ses.map _) _ ?_
    (w.Q.map f) (w.Q.map g) ?_ ?_ ?_
  · rw [← Functor.map_comp,X.π_up,Functor.map_comp]
  · simpa only [Functor.map_comp] using! congrArg w.Q.map (lf X.d)
  · simpa only [Functor.map_comp] using! congrArg w.Q.map (kg Y.dp)
  · have t := h.Q_zero wid (Margin.double (by rwa [u]))
    rwa [Functor.map_sub,Functor.map_add,w.Q.map_id,sub_eq_zero] at t

lemma reflects : ReflectsGInv w.echo :=
  Log.Complete.reflectsGInv S.sound.complete w.closed w.b

private lemma critical (ij : i ≠ j) (hs : s.val ∈ nulls w.seams)
    (X : w.green.Slice j q E) (Y : w.green.Slice j q D)
    (l : E ≤ D) (d : E + Twist.pair i j s.val = D)
    (hw : mass q.val = E.width j) :
    IsSplitMono (X.up Y l) := by
  apply ReflectsGInv.isSplitMono w.reflects
  change IsSplitMono (w.bump.Q.map (w.expand.map _))
  rw [w.expand_up]
  apply w.bump.critical_near (s := reindexCut s _ w.bump_lin) ij (fun x => hs x.1)
  · simp [← d]
  · simp [← hw]; rfl

theorem split_slant (ij : i ≠ j) (hs : s.val ∈ nulls w.seams)
    (X : w.green.Slice j q E) (Y : w.green.Slice j q D)
    (l : E ≤ D) (d : E + Twist.pair i j s.val = D) :
    IsSplitMono (X.up Y l) := by
  obtain ⟨r,c⟩ := Completes.exists_of_le X.mass_le
  let u : w.twists := unary j r.val
  have n : 0 ≤ u := unary_nonneg _ r.2
  have m := Twist.width_mono l j
  have e : (E - u).width j = mass q.val := by simp [u, ← c.total]
  let Z := Binary.slice w.binary (c.symm.green X.d) j q e.symm.le
  let T := Binary.slice w.binary (Y.d.sub_unary _ _ (c.symm.le.trans m)) j q (by
    rw [← e]; exact Twist.width_mono (sub_le_sub_right l _) j)
  have h := sub_le_sub_right l u
  have := w.critical ij hs Z T h (by rw [← d]; abel) e.symm
  have a := sub_le_self E n
  have b := sub_le_self D n
  have := Z.iso_off X w.binary a r c.apart (by simp)
  have := T.iso_off Y w.binary b r c.apart (by simp)
  rw [← IsIso.inv_hom_id_assoc (Z.up X a) (X.up Y l), Z.up_up, ← Z.up_up T Y h b]
  infer_instance

theorem split_slant_left (ij : i ≠ j) (hs : s.val ∈ nulls w.seams)
    (X : w.green.Slice i q E) (Y : w.green.Slice i q D)
    (l : E ≤ D) (d : E + Twist.pair i j s.val = D) :
    IsSplitMono (X.up Y l) :=
  w.split_slant (s := revCut s) ij.symm (fun x => Seam.rev_mem_nulls.mpr (hs x)) X Y l
    (by simpa using d)

structure Rises (i j : I) (t : Cut w.twists) : Prop where
  width : ∀ k, k ≠ i → k ≠ j → t.val.width k = 0
  splits {p : Cut w.poles} {D E : w.twists}
    (X : w.green.Slice i p E) (Y : w.green.Slice i p D)
    (l : E ≤ D) (d : E + t.val = D) :
    IsSplitMono (X.up Y l)

variable {w}

lemma rises_pair (ij : i ≠ j) (hs : s.val ∈ nulls w.seams) :
    w.Rises i j (seamCut i j s) where
  width k ki kj := by simp [ki,kj]
  splits X Y l d := w.split_slant_left ij hs X Y l d

lemma rises_unary (ij : i ≠ j) (p : Cut w.poles) :
    w.Rises i j (unaryCut j p) where
  width k _ kj := by simp [kj]
  splits X Y l d := X.split_same Y w.binary w.split l (by simp [← d,ij])

lemma Slant.rises {s t : Cut w.twists} (ij : i ≠ j) (h : w.Slant i j s t) :
    w.Rises i j s ∧ w.Rises i j t := by
  cases h with
  | seam hs p => exact ⟨rises_pair ij hs, rises_unary ij p⟩
  | disjoint hs ht _ => exact ⟨rises_pair ij hs, rises_pair ij ht⟩

end Port

namespace Seed
variable (S : Seed L M hr C) (k : I ↪ A) (a : J)
variable {D E U : Twist I P Seam} {i j : I} {s : Cut Seam}

lemma meet_seam (ij : i ≠ j) (hs : s.val ∈ nulls Seam) (u : U.Green)
    (d : D.Green) (e : E.Green) (h : D ≤ U)
    (g : E + Twist.pair i j s.val = D) (p : Cut P) (hp : mass p.val ≤ E.width i) :
    (S.view k a).fil u E ⊓ (S.view k a).fil u (D - unary i p.val) =
      (S.view k a).fil u (E - unary i p.val) := by
  have l : E ≤ D := by rw [← g]; exact le_add_of_nonneg_right (seamCut i j s).2
  let w := Port.single S k
  have hdp := hp.trans (Twist.width_mono l i)
  let X := Binary.slice w.binary (e.const _) i (constCut p _)
    (fun _ => by simpa using hp)
  let Y := Binary.slice w.binary (d.const _) i (constCut p _)
    (fun _ => by simpa using hdp)
  have l' : E.const w.u ≤ D.const w.u := Twist.le_iff_eval.mpr (fun _ => l)
  have := w.split_slant_left (s := constCut s _) ij (fun _ => hs) X Y l'
    (by simp [← g])
  have m : Mono ((w.sense () a).map (X.up Y l')) := inferInstance
  rw [w.sense_up] at m
  exact (S.measured k a).meet u (w.senseSlice () a X) (w.senseSlice () a Y) h l m

end Seed
end Widen
end BSD.P2

/-!
# Double: Double decreases on a slice
-/

namespace BSD.P2
open _root_.CategoryTheory CategoryTheory Limits Category Preadditive
open SharedCat

namespace Widen
open Log

-- uniform hypotheses on widening fields

section Triad

variable {C : Type*} [Category* C] [Preadditive C]
variable {A B X Y : C}

/-- Split bicartesian square via three masks. -/
structure Triad (l : A ⟶ B) (u : A ⟶ X) (p : B ⟶ Y) (q : X ⟶ Y) : Prop where
  w : l ≫ p = u ≫ q
  left : IsSplitMono l
  top : IsSplitMono p
  side : IsSplitMono q
  exists_masks : ∃ (f : Y ⟶ B) (g : Y ⟶ X) (r : Y ⟶ A),
    p ≫ f = 𝟙 B ∧ q ≫ g = 𝟙 X ∧ f ≫ p + g ≫ q - 𝟙 Y = r ≫ l ≫ p

namespace Triad

variable {l : A ⟶ B} {u : A ⟶ X} {p : B ⟶ Y} {q : X ⟶ Y}
variable (t : Triad l u p q)
include t

lemma map {D : Type*} [Category* D] [Preadditive D] (F : C ⥤ D) [F.Additive] :
    Triad (F.map l) (F.map u) (F.map p) (F.map q) := by
  rcases t with ⟨w,_,_,_,f,g,r,h,k,m⟩
  exact ⟨by rw [← F.map_comp,w,F.map_comp], inferInstance, inferInstance, inferInstance,
    F.map f, F.map g, F.map r,
    by rw [← F.map_comp,h,F.map_id], by rw [← F.map_comp,k,F.map_id],
    by simpa using congrArg F.map m⟩

lemma coordinates : ∃ (f : Y ⟶ B) (g : Y ⟶ X) (r : X ⟶ A),
    p ≫ f = 𝟙 B ∧ q ≫ f = r ≫ l ∧ f ≫ p + g ≫ q = 𝟙 Y := by
  rcases t with ⟨w,_,_,_,f,g,r,h,k,m⟩
  refine ⟨f,g - r ≫ u,q ≫ r,h,?_,?_⟩
  · rw [← cancel_mono p, assoc, assoc, assoc, ← m]
    simp [reassoc_of% k]
  · rw [sub_comp, ← add_sub_assoc, assoc, ← w, ← m]
    abel

lemma pull : IsPullback l u p q := by
  obtain ⟨f,_,r,h,k,_⟩ := t.coordinates
  have := t.left; have := t.side
  refine IsPullback.mk' t.w (fun _ _ _ e _ => (cancel_mono _).mp e) ?_
  intro _ a b e
  have x : (b ≫ r) ≫ l = a := by rw [assoc, ← k, ← assoc, ← e, assoc, h, comp_id]
  exact ⟨_,x,by rw [← cancel_mono q, assoc, ← t.w, ← assoc, x, e]⟩

lemma push : IsPushout l u p q := by
  obtain ⟨f,g,r,h,k,m⟩ := t.coordinates
  have := t.side
  have mg : g ≫ q = 𝟙 Y - f ≫ p := eq_sub_of_add_eq' m
  have pg : p ≫ g = 0 := by
    rw [← cancel_mono q, assoc, mg]; simp [reassoc_of% h]
  have qg : q ≫ g = 𝟙 X - r ≫ u := by
    rw [← cancel_mono q, assoc, mg, comp_sub, comp_id, ← assoc, k,
      sub_comp, id_comp, assoc, assoc, t.w]
  refine IsPushout.mk' t.w ?_ ?_
  · intro _ a b e e'
    rw [← id_comp a, ← m, add_comp, assoc, e, assoc, e', ← assoc, ← assoc, ← add_comp, m, id_comp]
  · intro _ a b e
    exact ⟨f ≫ a + g ≫ b, by simp [reassoc_of% h, reassoc_of% pg],
      by rw [comp_add, ← assoc, k, assoc, e, ← assoc q, qg]; simp⟩

end Triad
end Triad

open WidthVol Twist GreenDiagram

variable {A P : Type} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
variable [Mass P ℝ] [Apart P] [LatticeApart P] [Controls P] [ControlsMass P]
  [ControlsLattice P] [HasOrdinary P] [RefinesPole P]
variable {R : Type*} [Ring R] {L : Plot R} {M : Support A R}
variable {r : P} {hr : 0 ≤ mass r}
variable {J : Type*} {C : J → Type*} [∀ j, Category* (C j)]
  [∀ j, Abelian (C j)] [∀ j, Length (C j)]
variable {I ι : Type} [Finite I]
variable {S : Seed L M hr C}

namespace Port
variable {w : Port S I ι} {i j : I} {p : Cut w.poles} {ε : ι → ℝ}
variable {A₀ B X Y : w.twists}

lemma Secures.fix
    {A P : Type} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
    [Mass P ℝ] [Apart P] [LatticeApart P] [Controls P] [ControlsMass P]
    [ControlsLattice P] [HasOrdinary P] [RefinesPole P]
    {R : Type*} [Ring R] {L : Plot R} {M : Support A R}
    {r : P} {hr : 0 ≤ mass r}
    {J : Type*} {C : J → Type*} [∀ j, Category* (C j)]
    [∀ j, Abelian (C j)] [∀ j, Length (C j)]
    {I ι : Type} [Finite I]
    {S : Seed L M hr C}
    {w : Port S I ι} {i : I} {p : Cut w.poles} {X Y : w.twists} {s : Cut w.twists}
    {Z : w.green.Slice i p Y} {f : Z.ob ⟶ Z.ob}
    (h : w.Secures Z s f)
    (U : w.green.Slice i p X) (e : X + s.val = Y) (l : X ≤ Y) :
    U.up Z l ≫ f = U.up Z l := by
  have := eq_sub_of_add_eq e
  subst X
  rw [← cancel_epi U.π, Slice.π_up_assoc, Slice.π_up]
  exact h U.d

lemma Cost.factor {s : Cut w.twists} {Z : w.green.Slice i p Y} {f : Z.ob ⟶ Z.ob}
    (h : w.Cost Z j ε s f)
    (ij : i ≠ j) (m : w.Margin i j ε (mass p.val) Y.width)
    (off : ∀ k, k ≠ i → k ≠ j → s.val.width k = 0)
    (U : w.green.Slice i p X) (e : X + s.val = Y)
    {l : X ≤ Y} (split : IsSplitMono (U.up Z l))
    (fix : U.up Z l ≫ f = U.up Z l) :
    ∃ g, g ≫ w.Q.map (U.up Z l) = w.Q.map f ∧ w.Q.map (U.up Z l) ≫ g = 𝟙 _ := by
  have steps (x : ι) (a : J) : rk ((w.sense x a).map f) ≤
      len ((w.sense x a).obj U.ob) + ε x * ((mass p.val) x * w.spectator Y.width i j x) := by
    rw [slice_len, eval_width, two_axis _ ij,
      spect_congr _ (w' := w.sample Y.width x)
        (fun k ki kj => by simp [← e,sample,off k ki kj])]
    apply (h x a).trans
    rw [← e]
    apply le_of_eq
    simp [spectator,sample]
    ring
  obtain ⟨g,k⟩ := w.Q_factor _ split _ fix m steps
  exact ⟨g,k, by rw [← cancel_mono (w.Q.map (U.up Z l)), assoc, k, ← Functor.map_comp,
    fix, id_comp]⟩

/-- The square of slices for two decreases is split bicartesian
after passing to the near quotient. -/
theorem HasTwin.triad {s t : Cut w.twists} (h : w.HasTwin i j s t ε p)
    (ij : i ≠ j) (sl : w.Slant i j s t)
    (U : w.green.Slice i p A₀) (V : w.green.Slice i p B)
    (W : w.green.Slice i p X) (Z : w.green.Slice i p Y)
    (m : w.Margin i j ε (mass p.val) Y.width)
    (b : A₀ + s.val = B) (x : A₀ + t.val = X) (y : B + t.val = Y)
    (l : A₀ ≤ B) (u : A₀ ≤ X) (v : B ≤ Y) (r' : X ≤ Y) :
    Triad (w.Q.map (U.up V l)) (w.Q.map (U.up W u))
      (w.Q.map (V.up Z v)) (w.Q.map (W.up Z r')) := by
  have k : X + s.val = Y := by rw [← x, add_right_comm,b,y]
  have d : A₀ + (s+t).val = Y := by rw [Nonneg.coe_add, ← add_assoc,b,y]
  obtain ⟨f,g,H,K,F,G,N⟩ := w.twins h Z
    (by rw [← d,width_add]; exact le_add_of_nonneg_left (U.d.nn _))
  obtain ⟨S,T⟩ := sl.rises ij
  have a := S.splits U V l b
  have c := S.splits W Z r' k
  have d' := T.splits V Z v y
  refine ⟨by rw [← Functor.map_comp,← Functor.map_comp,Slice.up_up,Slice.up_up],
    inferInstance, inferInstance, inferInstance, ?_⟩
  have hx := H.fix W k r'
  have hb := K.fix V y v
  obtain ⟨_,xf,hf⟩ := F.factor ij m S.width W k c hx
  obtain ⟨_,bg,hg⟩ := G.factor ij m T.width V y d' hb
  have ha : U.up Z (l.trans v) ≫ (f+g - 𝟙 _) = U.up Z (l.trans v) := by
    rw [comp_sub,comp_add,comp_id, ← U.up_up W Z u r',assoc,hx,U.up_up,
      ← U.up_up V Z l v,assoc,hb,add_sub_cancel_right]
  obtain ⟨r,n,_⟩ := N.factor ij m.double
    (fun k ki kj => by simp [S.width k ki kj, T.width k ki kj]) U d
    (by rw [← U.up_up V Z l v]; infer_instance) ha
  exact ⟨_,_,r,hg,hf, by rw [xf,bg, ← Functor.map_comp, Slice.up_up, n,
    Functor.map_sub,Functor.map_add,w.Q.map_id,add_comm]⟩

end Port
end Widen
end BSD.P2

end OAI.NumberTheory.BirchSwinnertonDyer
