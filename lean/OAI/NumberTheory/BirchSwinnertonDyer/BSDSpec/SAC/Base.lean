module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC.JointRules
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC.ComparatorSACStock
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC.Spectral.Formula
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC.Contact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Sheet.Spectate
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LengthBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LenRank

/-!
Forward direction and unboxing. A solution satisfies the rules.
For checking the converse direction, the weights are forced and
we can recenter at a wire of the implementation.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC

open BSD _root_.CategoryTheory CategoryTheory Limits MonoidalCategory
open Ordinary

attribute [local instance 2000] Preorder.smallCategory

variable {w : Weights}

variable {C : Type 1} [SmallCategory C] [Abelian C] [MonoidalCategory C]

theorem JointRules.weights_eq {A : Stock w} (h : JointRules A) : w = weights := by
  have widths : w.width = weights.width := by
    apply LinearMap.ext
    intro p
    induction p using Subtype.rec with | _ f hf =>
    refine Submodule.span_induction
      (p := fun f hf => w.width ⟨f,hf⟩ = weights.width ⟨f,hf⟩) ?_ ?_ ?_ ?_ hf
    · rintro _ (rfl | ⟨c,rfl⟩)
      · exact w.width_H.trans weights.width_H.symm
      · exact (w.cell c).trans (weights.cell c).symm
    · exact (map_zero w.width).trans (map_zero weights.width).symm
    · exact fun x y hx hy h1 h2 => (map_add w.width ⟨_,hx⟩ ⟨_,hy⟩).trans
        ((congrArg₂ (·+·) h1 h2).trans (map_add weights.width ..).symm)
    · exact fun c x hx e => (map_smul w.width c ⟨_,hx⟩).trans
        ((congrArg (c • ·) e).trans (map_smul weights.width ..).symm)
  have e (s) : w.μ s = weights.μ s ∧ w.ν s = weights.ν s ∧ w.energy s = weights.energy s := by
    obtain ⟨F,p,_,hp⟩ := w.presents s
    obtain ⟨a,b,_⟩ := w.integrals _ _ _ hp
    obtain ⟨a',b',_⟩ := weights.integrals _ _ _ hp
    refine ⟨a.trans a'.symm,b.trans b'.symm,?_⟩
    let M := fun i => ((h.energy F).models i).some
    exact mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0)
      (((h.energy F).energy _ _ _ hp).2 M |>.unique
        (((Spectral.formula F).energy _ _ _ hp).2 M))
  have μ : w.μ = weights.μ := LinearMap.ext fun s => (e s).1
  have ν : w.ν = weights.ν := LinearMap.ext fun s => (e s).2.1
  have energy : w.energy = weights.energy := funext fun s => (e s).2.2
  generalize weights = w' at *
  cases w; cases w'; simp_all only

private theorem wire_exists [SharedCat.TensorExact C] [SharedCat.Length C]
  [SharedCat.Length.Multiplicative C] [SharedCat.Length.Complete C]
    (F : Pole ⥤ C) (h : Sections weights F) :
    ∃ W : P2.Wire C, wire W = F ∧ W.Standard := by
  choose g e using poles_surjective
  have mg : Monotone g := fun _ _ le =>
    (poles_le ..).mp (by rwa [e,e])
  have cancel : poles_mono.functor ⋙ mg.functor = 𝟭 _ := by
    exact CategoryTheory.Functor.ext (fun A => poles_injective (e _))
      (fun _ _ _ => Subsingleton.elim ..)
  let W : P2.Wire C := {
    toFunctor := mg.functor ⋙ F
    mono := fun f => h.mono (mg (leOfHom f))
    inf_cut := fun {p q r} a b => by
      obtain ⟨D,d,eqD,cut⟩ := h.minimum (g p) (g q)
      have : D = g (p ⊓ q) := by
        apply poles_injective
        rw [e]
        have : poles D = poles (g p) ⊓ poles (g q) := by
          ext x
          exact congrFun eqD (labels x)
        rwa [e, e] at this
      subst D
      exact cut (g r) (mg a) (mg b) }
  refine ⟨W, ?_, fun p => ?_⟩
  · exact congrArg (· ⋙ F) cancel
  · exact (h.length (g p)).trans (by rw [width_eq, e]; rfl)

@[elab_as_elim]
theorem onWire {motive : Stock weights → Prop} (a : Stock weights)
    (step : ∀ (C : Type 1) [SmallCategory C] [Abelian C] [MonoidalCategory C]
        [Linear ℚ C] [SymmetricCategory C]
        [SharedCat.TensorExact C] [SharedCat.Length C]
        [SharedCat.Length.Multiplicative C] [SharedCat.Length.Complete C]
        (W : P2.Wire C) (h : W.Standard) (j), motive (stock W h j)) : motive a := by
  rcases a with @⟨C,_,_,_,_,_,L,F,h,j⟩
  let : SharedCat.TensorExact C :=
    { leftColim := fun _ => (Length.tensorLeft _).2
      rightColim := fun _ => (Length.tensorRight _).2
      flat := fun _ => ⟨(Length.tensorLeft _).1,(Length.tensorRight _).1⟩ }
  let : SharedCat.Length C := .ofLen
    ⟨len, (Length.faithful _).mpr, Length.nonneg,
      Length.invariant, fun h => Length.additive _ h⟩ (fun {_} => (Length.faithful _).mp)
  let : SharedCat.Length.Multiplicative C := ⟨Length.multiplicative, Length.unit⟩
  let : SharedCat.Length.Complete C := .of_completeSpace fun X => by
    let m : MetricSpace (Subobject X) := inferInstance
    obtain ⟨t,d,c⟩ := Length.complete X
    have : t = m := MetricSpace.ext <| Dist.ext <| funext fun a => funext fun b => d a b
    subst t; exact c
  obtain ⟨W, rfl, hW⟩ := wire_exists F h
  exact step C W hW j

/-! ## One number on either side -/

section

variable [Length C] {W : Pole ⥤ C} {j : Jets W} {u : Ultrafilter ℕ}

attribute [local instance] meetSet

theorem Ordinary.Laws.one (h : Laws u w j)
    {I : Type} [Finite I] {s : I → Slot}
    (hd : Pairwise fun i k => ¬ (s i).Same (s k))
    {B : Pole} {e : Expr (Marker s)} {t} {p : Profile} (he : w.width p.val = w.width B)
    {F} {G : Bases s} (hf : Based s F) (hr : Ready (s := s) F ⟨p,e,t⟩)
    (hg : ∀ i, (G i).Over F.K) :
    IsGreatest (rates u F G p.val (fun _ : Unit => ⟨p,e,t⟩))
      (ENNReal.ofReal (size (e.weak (marks j B) t))) := by
  let z := B - p.val
  have hz : w.width z = 0 := by simp [z, he]
  let a := e.weak (marks j (p.val+z)) t
  let b := cut p.val j z (s := s) ⟨p,e,t⟩ le_rfl
  have ba : b = a := by
    change imageSubobject (a.arrow ≫ W.map (𝟙 _)) = a
    simp
    rw [imageSubobject_mono, Subobject.mk_arrow]
  have glb : IsGLB (Set.range (fun _ : Unit => b)) (⨅ _ : Unit, b) :=
    (Length.meets _).choose_spec
  have : (⨅ _ : Unit, b) = a := by
    simp only [Set.range_const] at glb
    exact (glb.unique isGLB_singleton).trans ba
  conv_rhs => rw [show B = p.val+z by dsimp [z]; abel]
  unfold a at this
  rw [← this]
  exact h.lengths _ hd _ _ _ (fun _ => le_rfl) _ hz _ hf hr.1 (fun _ => hr) hg

/-- Agreement with any full system at a single question, hence
also with each other. Use the ordinary profile, bases, field
and (possibly per-question) ultrafilter provided by the rule. -/
theorem JointRules.agrees {A : Stock w} (ha : JointRules A)
    (hj : ∀ v : Ultrafilter ℕ, v.toFilter ≤ Filter.atTop → Laws v w j)
    {I : Type} [Finite I] {s : I → Slot}
    (hd : Pairwise fun i k => ¬ (s i).Same (s k))
    (B : Pole) (e : Expr (Marker s)) (t) :
    size (e.weak (marks A.jets B) t) = size (e.weak (marks j B) t) := by
  obtain ⟨v,hv,p,he,F,G,hf,hr,hg,h⟩ := ha.jet s hd B e t
  exact (ENNReal.ofReal_eq_ofReal_iff (Length.nonneg _) (Length.nonneg _)).mp
    (h.unique ((hj v hv).one hd he hf hr hg))

private theorem profile_at (w : Weights) (B : Pole) :
    ∃ p : Profile, w.width p.val = w.width B := by
  refine ⟨⟨w.width B • H, fun z => ?_⟩, ?_⟩
  · change w.width B * infinity.indicator 1 _ = _
    simp [infinity]
  · change w.width (w.width B • H) = _
    rw [map_smul, w.width_H, smul_eq_mul, mul_one]

/-! ## Solution implies the tests -/

omit [Length C] in
private theorem lowered_nopins (A B : Pole) :
    lowered W A B noPin noPin = ⊤ := by
  suffices ∀ A' B', A' = A → B' = B → ∀ (a : A' ≤ A) (b : B' ≤ B),
      imageSubobject (inc W a ⊗ₘ inc W b) = ⊤ from
    this _ _ (sub_zero A) (sub_zero B) _ _
  rintro _ _ rfl rfl _ _
  change imageSubobject (W.map (𝟙 _) ⊗ₘ W.map (𝟙 _)) = _
  simp
  rw [imageSubobject_mono]; rfl

private theorem controlled_pair (w : Weights) (P Q : Prescription) :
    ∃ (n : ℕ) (s : Fin n → Seam) (c : ℝ), 0 ≤ c ∧
      Controlled w s c P ∧ Controlled w s c Q := by
  let s : Fin 2 → Seam := ![P.s,Q.s]
  let c := max 1 (max (w.width P.pin.val) (w.width Q.pin.val))
  have hc : 1 ≤ c := le_max_left ..
  have h (R : Prescription) (i : Fin 2) (e : R.s = s i) (d : w.width R.pin.val ≤ c) :
      Controlled w s c R := by
    refine ⟨d, (fun j => if j = i then 1 else 0), fun j => ?_, ?_⟩
    · dsimp only
      split <;> simp <;> linarith
    · simp [e, ite_smul]
  exact ⟨2, s, c, zero_le_one.trans hc, h _ 0 rfl (le_max_of_le_right (le_max_left ..)),
    h _ 1 rfl (le_max_of_le_right (le_max_right ..))⟩

theorem Sharp.fourRules (h : Sharp w W) : FourRules w W where
  null_length := h.null_length
  restriction := h.restriction
  large x hx hxc := by
    let P : Prescription := ⟨x, hx, hxc, noPin⟩
    obtain ⟨n,s,c,hc,hp,_⟩ := controlled_pair w P P
    obtain ⟨r,hr⟩ := h.rules s c
    refine ⟨r, fun A B a b => ?_⟩
    have h0 : w.width noPin.val = 0 := map_zero _
    simpa only [imposed, P, lowered_nopins, top_inf_eq, h0, sub_zero] using
      (hr A B a b _ hp).1 _ (h0.le.trans hc)
  guard P Q d V g := by
    obtain ⟨n,s,c,_,hp,hq⟩ := controlled_pair w P Q
    obtain ⟨r,hr⟩ := h.rules s c
    exact ⟨r, fun A B a b => (hr A B a b _ hp).2 _ hq d V g⟩

theorem Solution.jointRules {A : Stock w} (h : Solution A) : JointRules A where
  energy := h.energy
  sharp := h.sharp.fourRules
  entropy := h.entropy
  jet s hd B e t := by
    have hu : (Ultrafilter.of (Filter.atTop : Filter ℕ)).toFilter ≤ Filter.atTop :=
      Ultrafilter.of_le _
    have j := h.jets _ hu
    obtain ⟨p,he⟩ := profile_at w B
    let G : Bases s := fun i => (j.geometry _).2.2.choose
    obtain ⟨F,f,_,r,g⟩ := j.field s G p (fun _ : Unit => ⟨p,e,t⟩)
    exact ⟨_,hu,p,he,F,G,f,r (),g,j.one hd he f (r ()) g⟩


end

/-! ## The sharpness predicate is the four rules -/

private lemma seam_preimage (p : P2.Profile) (h : p.Smooth) :
    ∃ s, (seams s).toProfile = p := by
  obtain ⟨s,e⟩ := seams_surjective ⟨p,h⟩
  exact ⟨s,by rw [e]⟩

private lemma rx_preimage (P : P2.Rx) (h : P.Good) (hy : P.y = 0) :
    ∃ R, rx R = P := by
  obtain ⟨s,e⟩ := seam_preimage P.seam h.smooth
  obtain ⟨u,eu⟩ := pins_surj _ h.nonneg.2.1 h.pinned.1
  have ns := e.symm ▸ (show 0 ≤ P.seam from h.nonneg.1)
  have cs := e.symm ▸ h.compact
  exact ⟨⟨s,(seams_nonneg _).mp ns,(seams_compact _).mp cs,u⟩, P2.Rx.ext e eu hy.symm⟩

private lemma apart_of_disj (P Q : Prescription) (h : rx P ⊓ rx Q = 0) : Apart P Q := by
  constructor
  · intro z
    obtain ⟨z,rfl⟩ := clock.surjective z
    have d : min (P.s.val (clock z)) (Q.s.val (clock z)) = 0 :=
      congrArg (fun R => R.seam z) h
    rcases min_choice (P.s.val (clock z)) (Q.s.val (clock z)) with a|a
    · rw [← a,d,zero_mul]
    · rw [← a,d,mul_zero]
  · exact (poles_apart ..).mp ((P2.Pole.apart_iff (pins_nonneg _) (pins_nonneg _)).mpr
      (congrArg P2.Rx.x h))

variable [SharedCat.TensorExact C] [SharedCat.Length C]
  [SharedCat.Length.Multiplicative C] [SharedCat.Length.Complete C] {W : P2.Wire C}

private theorem sq_guard (h : FourRules weights (wire W)) : W.square.HasGuard := by
  intro P Q V hs
  obtain ⟨P,rfl⟩ := rx_preimage _ hs.left hs.y_left
  obtain ⟨Q,rfl⟩ := rx_preimage _ hs.right hs.y_right
  obtain ⟨V,rfl⟩ := pins_surj _ hs.guards.nonneg hs.guards.pin
  obtain ⟨r,hr⟩ := h.guard _ _ (apart_of_disj _ _ hs.disj) _ (Local.guard_iff.mpr hs.guards)
  refine P2.eventually_wideRects.mpr ⟨r, ?_⟩
  rintro ⟨a,b⟩
  obtain ⟨a,rfl⟩ := poles_surjective a
  obtain ⟨b,rfl⟩ := poles_surjective b
  intro ha hb
  specialize hr a b ha hb
  rw [lowered_eq, imposed_eq, imposed_eq] at hr
  exact hr

theorem FourRules.square [BraidedCategory C]
    (h : FourRules weights (wire W)) (hw : W.Standard) : W.square.IsSharp 1 where
  guardRule := sq_guard h
  guardSwap := by
    let E : W.square.Image W.square.swap 1 :=
      { F := 𝟭 C
        scale := fun X => (one_mul _).symm
        app := fun i => β_ _ _
        naturality := fun e => BraidedCategory.braiding_naturality (W.incl e.1) (W.incl e.2) }
    intro P Q V hs
    exact E.guardRule (sq_guard h) hs
  lengths D := by
    rw [one_mul, ← hw, ← hw]
    exact Length.multiplicative (W.obj _) (W.obj _)
  nullLength {p} hp hs hn := by
    obtain ⟨s,rfl⟩ := seam_preimage p hs
    rintro ⟨a,b⟩
    obtain ⟨a,rfl⟩ := poles_surjective a
    obtain ⟨b,rfl⟩ := poles_surjective b
    rw [one_mul, ← jointKernel_eq]
    exact h.null_length _ ((seams_nonneg _).mp hp) hn.energy_eq_zero _ _
  pullback {p} hp hs := by
    obtain ⟨s,rfl⟩ := seam_preimage p hs
    rintro ⟨a,b⟩ ⟨c,d⟩ le
    obtain ⟨a,rfl⟩ := poles_surjective a
    obtain ⟨b,rfl⟩ := poles_surjective b
    obtain ⟨c,rfl⟩ := poles_surjective c
    obtain ⟨d,rfl⟩ := poles_surjective d
    rw [← jointKernel_eq, ← jointKernel_eq]
    exact h.restriction _ ((seams_nonneg _).mp hp)
      ((poles_le ..).mp le.1) ((poles_le ..).mp le.2)
  eventualLength {p} hp hs hc := by
    obtain ⟨s,rfl⟩ := seam_preimage p hs
    obtain ⟨r,hr⟩ := h.large _ ((seams_nonneg _).mp hp) ((seams_compact _).mp hc)
    refine P2.eventually_wideRects.mpr ⟨r, ?_⟩
    rintro ⟨a,b⟩
    obtain ⟨a,rfl⟩ := poles_surjective a
    obtain ⟨b,rfl⟩ := poles_surjective b
    intro ha hb
    rw [one_mul, ← jointKernel_eq]
    simp only [P2.Rx.B, P2.Rx.predLen, P2.Rx.mu, P2.Rx.nu, P2.Rx.x_ofSeam, P2.Rx.y_ofSeam,
      P2.Pole.width_zero, add_zero]
    exact hr _ _ ha hb

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC
