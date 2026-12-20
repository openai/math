module
public import OAI.NumberTheory.EllipticRank.Flux.Wheel

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Flux

open Gems FQ OAI.NumberTheory.RankCircuits NSA HX Growth
open scoped OAI.NumberTheory.EllipticRank.FQ
set_option synthInstance.maxSize 4096
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi

variable {z : FQ.Input}

namespace Wheel

variable {G : Scale} {kx : Sig G} {C : HX G kx} {s : Obs G}
  {Ω I : NSA.Obj.{0}} {D : ℕˢ} {X Y V Z : C.Obj} [G.Small I]

abbrev OddStock (X : C.Obj) := (Hom.id X + Hom.id X).Injective

open HX.Obj

/-- If doubling injective, can halve within every cut (dimension). -/
theorem half (h : OddStock X) (U : X.Sub) (x : X.El s) (hx : x+x ∈ₕ U) : x ∈ₕ U := by
  have e : (Hom.id X + Hom.id X).image U = U := by
    refine Sub.eq_of_le_of_dim_ge ?_ (h.dim_image U).ge
    rw [Hom.image_le]
    intro t y hy
    simpa using U.add_mem hy hy
  rw [← h.apply_mem_image,e]
  simpa using hx

theorem odd_power (h : OddStock V) : OddStock (V.pow I) := by
  rw [OddStock,Hom.injective_iff_top]
  intro x y e
  ext i
  apply h
  simpa using congrArg (fun z => El.eval z i) e

abbrev Stays (U : X.Sub) (f : X ⟶ₕ X) := f.image U ≤ U

theorem Stays.mem {U : X.Sub} {f : X ⟶ₕ X} (p : Stays U f)
    {x : X.El s} (hx : x ∈ₕ U) : f x ∈ₕ U :=
  p (f.mem_image_of_mem hx)

/-- Factor a stable cut in a product along a sign flip. -/
theorem halve (h : OddStock X) (W : (X ×ₕ Y).Sub)
    (flip : Stays W ((-Hom.id X).prod (Hom.id Y))) :
    W = ((Hom.fst X Y).image W).prod ((Hom.snd X Y).image W) := by
  have cut (z : (X ×ₕ Y).El ⊤) (hz : z ∈ₕ W) : z.fst.pair 0 ∈ₕ W := by
    let T := ((Hom.id X).pair (0 : X ⟶ₕ Y)).preimage W
    have m : z.fst ∈ₕ T := by
      apply half h
      unfold T
      rw [Hom.mem_preimage]
      convert W.sub_mem hz (flip.mem hz) using 2
      ext <;> simp
    simpa [T] using m
  ext z
  rw [Sub.mem_prod,Hom.mem_image,Hom.mem_image]
  constructor
  · exact fun hz => ⟨⟨z,hz,by simp⟩,⟨z,hz,by simp⟩⟩
  · simp only [Hom.fst_apply,Hom.snd_apply]
    rintro ⟨⟨a,ha,e⟩,⟨b,hb,d⟩⟩
    convert W.add_mem (cut a ha) (W.sub_mem hb (cut b hb)) using 2
    ext <;> simp [e,d]

theorem Stays.push {U : X.Sub} {f : X ⟶ₕ X} (p : Stays U f) {g : Y ⟶ₕ Y} {q : X ⟶ₕ Y}
    (e : g.comp q = q.comp f) : Stays (q.image U) g := by
  rw [Stays,← Hom.image_comp,e,Hom.image_comp]
  exact q.image_mono p

variable (w : Wheel Ω I D) (b : fixed Bool) {W : (V.pow I).Sub}

open Classical

/-- Projector to slots satisfying a legal predicate. -/
def mask (V : C.Obj) (p : I → Prop) : V.pow I ⟶ₕ V.pow I :=
  Hom.pi (fun i => if p i then Hom.eval _ i else 0)

@[legal] theorem legal_mask : Legal (mask (I := I) V) := by unfold mask; legal

theorem eval_mask {p : I → Prop} (x : (V.pow I).El s) (i : I) (lp : Legal p := by legal) :
    (mask V p x).eval i = if p i then x.eval i else 0 := by
  rw [mask,Hom.eval_pi]
  split <;> simp

theorem stays_mask (h : OddStock V) {a} (p : Stays W (w.row V b a))
    (e : ∀ j, w.src a j = j) :
    Stays W (mask V (w.mute b a)) := by
  rw [Stays,Hom.image_le,Sub.le_iff]
  intro x hx
  rw [Hom.mem_preimage]
  apply half (odd_power h)
  convert W.sub_mem hx (p.mem hx) using 2
  ext i
  rw [El.eval_add,El.eval_sub,eval_mask,eval_row,e]
  split <;> simp

/-- Slots surviving all pure-sign masks in `p` that keep `i`. -/
@[internal] def keepsPred (i : I) : IPred Ω ⟶ᵢ IPred I :=
  ★(fun p j => ∀ a, p a → (∀ k, w.src a k = k) → w.mute b a i → w.mute b a j)

@[internal] def keeps (i : I) (p : IPred Ω) (j : I) : Prop :=
  j ∈ w.keepsPred b i p

@[legal] theorem legal_keeps (i : I) : Legal (w.keeps b i) := by
  unfold keeps
  legal

theorem full_keeps (i j) : w.keeps b i IPred.fullP j ↔ j = i := by
  standardize
  constructor
  · intro h
    by_contra z
    obtain ⟨a,e,m,k⟩ := w.separate b _ _ (Ne.symm z)
    exact k (h a trivial e m)
  · rintro rfl _ _ _ l; exact l

/-- Stable under individual slot projectors.
  Successive masking down to slot: leakage relative to original cut cannot increase
  (each mask preserves the cut); telescope. -/
theorem stays_cell [G.Small Ω] (h : OddStock V) (q : ∀ a, Stays W (w.row V b a)) (i : I) :
    (Hom.single (fun _ => V) i).image ((Hom.eval _ i).image W) ≤ W := by
  have step (p : IPred Ω) (a : Ω) :
      ((mask V (w.keeps b i (IPred.plus a p))).image W).leak W ≤
      ((mask V (w.keeps b i p)).image W).leak W := by
    by_cases ok : (∀ k, w.src a k = k) ∧ w.mute b a i
    · have eq (j) : w.keeps b i (IPred.plus a p) j ↔ w.keeps b i p j ∧ w.mute b a j := by
        standardize with ok
        grind
      have g := w.stays_mask b h (q a) ok.1
      have e : mask V (w.keeps b i (IPred.plus a p)) =
          (mask V (w.keeps b i p)).comp (mask V (w.mute b a)) := by
        ext x j
        rw [Hom.comp_apply,eval_mask,eval_mask,eval_mask]
        simp [eq,ite_and]
      rw [e,Hom.image_comp]
      exact Sub.leak_mono_left ((mask V _).image_mono g) _
    · have e : w.keeps b i (IPred.plus a p) = w.keeps b i p := by
        ext j
        standardize with ok
        grind
      rw [e]
  have e : mask V (w.keeps b i IPred.fullP) =
      (Hom.single (fun _ => V) i).comp (Hom.eval _ i) := by
    ext x j
    rw [eval_mask,Hom.comp_apply,Hom.eval_apply,Hom.eval_single]
    simp only [full_keeps]
    split <;> simp_all only
  have f : mask V (w.keeps b i IPred.emptyP) = Hom.id _ := by
    ext x j; rw [eval_mask,ite_eq_left,Hom.id_apply]
    standardize; simp
  have d := ipred_telescope (fun p => ((mask V (w.keeps b i p)).image W).leak W)
    (fun p a _ => step p a)
  rw [e,f,Hom.image_comp,show (Hom.id _).image W = W by ext; simp [hx_mem]] at d
  exact Sub.leak_eq_zero.mp (le_antisymm (by simpa using d) (Sub.leak_nonneg ..))

/-- Stability under slot projectors gives product form;
  transitivity makes components equal. -/
theorem uniform [G.Small Ω] [Nonempty I] (h : OddStock V)
    (q : ∀ a, Stays W (w.row V b a)) :
    ∃ U : V.Sub, W = U.pow I := by
  have e (i j : I) : (Hom.eval _ j).image W ≤ (Hom.eval _ i).image W := by
    obtain ⟨a,r⟩ : ∃ a, w.src a i = j := by standardize; exact w.transit i j
    rw [Hom.image_le]
    intro s x hx
    rw [Hom.mem_preimage,Hom.eval_apply]
    have t := (Hom.eval _ i).mem_image_of_mem ((q a).mem hx)
    rw [Hom.eval_apply,eval_row,r] at t
    split at t <;> simpa using t
  obtain ⟨i⟩ := ‹Nonempty I›
  refine ⟨(Hom.eval _ i).image W,le_antisymm ?_ ?_⟩
  · rw [Sub.le_iff]
    intro x hx
    rw [Sub.mem_pi]
    exact fun j => (e i j) (Hom.mem_image.mpr ⟨x,hx,by simp⟩)
  · rw [Sub.pow, Sub.pi_eq_join]
    exact Sub.join_le (fun j => ((Hom.single _ j).image_mono (e j i)).trans (w.stays_cell b h q j))

theorem isolate :
    ∃ a, (w.row V b a = -Hom.id _) ∧ ∀ c, c ≠ b → w.row V c a = Hom.id _ := by
  obtain ⟨a,l,r⟩ : ∃ a, (∀ i, w.src a i = i) ∧ ∀ c i, w.mute c a i ↔ c = b := by
    standardize; exact w.isolate b
  refine ⟨a,?_,fun c hc => ?_⟩
  · ext x i; simp [eval_row,r,l]
  · ext x i; simp [eval_row,r,hc,l]

theorem peel [G.Small Ω] [Nonempty I] (h : OddStock V) (s : Ω → (Z ⟶ₕ Z))
    {T : (V.pow I ×ₕ Z).Sub}
    (q : ∀ a, Stays T ((w.row V b a).prod (s a)))
    (e : ∃ a, w.row V b a = -Hom.id _ ∧ s a = Hom.id _) :
    ∃ U : V.Sub, ∃ R : Z.Sub, T = (U.pow I).prod R ∧ ∀ a, Stays R (s a) := by
  obtain ⟨a,f,r⟩ := e
  have sp := halve (odd_power h) T (by simpa [f,r] using q a)
  obtain ⟨U,u⟩ := w.uniform b h (W := (Hom.fst _ _).image T) (fun g =>
    (q g).push (by apply Hom.ext; intro x; simp))
  rw [u] at sp
  exact ⟨U,_,sp,fun g => (q g).push (by apply Hom.ext; intro x; simp)⟩

/-- Every symmetric cut has diagonal form. -/
theorem unfold_swing [G.Small Ω] [Nonempty I] (h : OddStock V)
    {T : (V.pow I ×ₕ (V.pow I ×ₕ Z)).Sub}
    (q : ∀ a, (w.swing V Z a).image T = T) :
    ∃ U S : V.Sub, ∃ R : Z.Sub, T = (U.pow I).prod ((S.pow I).prod R) := by
  obtain ⟨a,f,d⟩ := w.isolate (V := V) (std false)
  obtain ⟨U,L,t,k⟩ := w.peel (std false) h
    (fun g => (w.row V (std true) g).prod (Hom.id Z)) (T := T) (fun g => (q g).le)
    ⟨a,f,by
      rw [d _ (by standardize; decide)]
      apply Hom.ext; intro x; simp⟩
  obtain ⟨g,r,_⟩ := w.isolate (V := V) (std true)
  obtain ⟨S,R,l,_⟩ := w.peel (std true) h (fun _ => Hom.id Z) k ⟨g,r,rfl⟩
  exact ⟨U,S,R,by rw [t,l]⟩
