module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Slice
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.H1Restriction
public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Group

/-!
# Degree one Shapiro in slot coordinates
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur.Coef

open Function TopologicalSpace Topology Filter Common
open CRep (H1)

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {U V : Type*}

/-- Locally constant substitution. -/
lemma lcBind {f : X → U} (hf : IsLocallyConstant f) (g : U → X → V)
    (hg : ∀ u, IsLocallyConstant (g u)) :
    IsLocallyConstant fun x ↦ g (f x) x := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  filter_upwards [hf.eventually_eq x, (hg (f x)).eventually_eq x] with y h k
  rwa [h]

lemma lcCurry [CompactSpace Y] {f : X → Y → U}
    (hf : IsLocallyConstant fun r : X × Y ↦ f r.1 r.2) :
    IsLocallyConstant f := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  have : IsLocallyConstant fun r : X × Y ↦ f r.1 r.2 = f x r.2 :=
    hf.comp₂ (hf.comp_continuous (continuous_const.prodMk continuous_snd)) Eq
  have ho : IsOpen {r : X × Y | f r.1 r.2 = f x r.2} := this {p | p}
  filter_upwards [(isClosedMap_fst_of_compactSpace _ ho.isClosed_compl).isOpen_compl.mem_nhds
    (x := x) (by rintro ⟨⟨x, y⟩, h, rfl⟩; exact h rfl)] with x' h
  ext y
  by_contra hn
  exact h ⟨(x', y), hn, rfl⟩

variable {R G A B : Type} [CommRing R] [Group G] [TopologicalSpace G]
  [CommGroup A] [TopologicalSpace A] [AddCommGroup B]

def Tiny (p : ℕ) (x : B) : Prop := ∃ n : ℕ, p^n • x = 0

variable {p : ℕ}

theorem Tiny.map {x : B} (h : Tiny p x) {V : Type} [AddCommGroup V] {F : Type*} [FunLike F B V]
    [AddMonoidHomClass F B V] (f : F) : Tiny p (f x) :=
  h.imp fun n hn ↦ by rw [← map_nsmul, hn, map_zero]

theorem Tiny.sub {x y : B} (h : Tiny p x) (h' : Tiny p y) : Tiny p (x - y) := by
  obtain ⟨n, hn⟩ := h
  obtain ⟨m, hm⟩ := h'
  exact ⟨n + m, by rw [smul_sub, pow_add, mul_smul _ _ y, hm, mul_comm, mul_smul, hn, smul_zero,
    smul_zero, sub_zero]⟩

theorem Tiny.add {x y : B} (h : Tiny p x) (h' : Tiny p y) : Tiny p (x + y) := by
  simpa using h.sub (h'.map (-AddMonoidHom.id B))

/-- Identification with locally constant functions from A to p-power torsion in B. -/
structure Slots (p : ℕ) (κ : G →ₜ* A) (ρ : G →* AddMonoid.End B) (D : CRep R G) where
  smooth x : IsLocallyConstant fun g => ρ g x
  slot : A → D →+ B
  act a g d : slot a (D.ρ g d) = ρ g (slot (a / κ g) d)
  tiny a d : Tiny p (slot a d)
  lc d : IsLocallyConstant fun a => slot a d
  ext {d e} : (∀ a, slot a d = slot a e) → d = e
  lift (f : A → B) : IsLocallyConstant f → (∀ a, Tiny p (f a)) → ∃ d, ∀ a, slot a d = f a

namespace Slots

variable {κ : G →ₜ* A} {ρ : G →* AddMonoid.End B} {D : CRep R G}
  (s : Slots p κ ρ D)

def restrict {G' : Type} [Group G'] [TopologicalSpace G'] (f : G' →ₜ* G) :
    Slots p (κ.comp f) (ρ.comp f.toMonoidHom) (D.res f) where
  smooth x := (s.smooth x).comp_continuous f.continuous
  slot := s.slot
  act a g := s.act a (f g)
  tiny := s.tiny
  lc := s.lc
  ext := s.ext
  lift := s.lift

lemma transport (z : D.Z1) (g : G) {h h' : G} (e : g * h = h' * g)
    (hh : κ h' = 1) (a : A) :
    ρ g (s.slot a (z h)) =
      s.slot (a * κ g) (z h') + (ρ h' (s.slot (a * κ g) (z g)) - s.slot (a * κ g) (z g)) := by
  simpa [add_sub_assoc, s.act, hh]
    using congrArg (s.slot (a * κ g)) (z.conjugate g e)

lemma build [CompactSpace A] (f : G → A → B)
    (lc : IsLocallyConstant fun r : G × A ↦ f r.1 r.2) (tiny : ∀ g a, Tiny p (f g a))
    (mul : ∀ g h a, f (g * h) a = f g a + ρ g (f h (a / κ g))) :
    ∃ z : D.Z1, ∀ g a, s.slot a (z g) = f g a := by
  choose z hz using fun g ↦ s.lift (f g)
    (lc.comp_continuous (continuous_const.prodMk continuous_id)) (tiny g)
  refine ⟨.mk z (IsLocallyConstant.continuous ?_) (fun g h ↦ s.ext fun a ↦ ?_), hz⟩
  · rw [IsLocallyConstant.iff_eventually_eq]
    intro g
    filter_upwards [(lcCurry lc).eventually_eq g] with h e
    exact s.ext fun a ↦ by rw [hz, hz, e]
  · rw [hz, map_add, hz, s.act, hz, mul]

def Dies (z : D.Z1) (a : A) : Prop :=
  ∃ x, Tiny p x ∧ ∀ g : G, κ g = 1 → s.slot a (z g) = ρ g x - x

/-- Affine action on the slots. -/
private def step (z : D.Z1) (g : G) (a : A) (x : B) : B :=
  ρ g x - s.slot (a * κ g) (z g)

private lemma step_mul (z : D.Z1) (g h : G) (a : A) (x : B) :
    s.step z (g * h) a x = s.step z g (a * κ h) (s.step z h a x) := by
  rw [step, step, step, map_mul, map_mul, z.mul, map_add, s.act, map_sub,
    mul_comm (κ g), ← mul_assoc, mul_div_cancel_right]
  rw [show (ρ g * ρ h) x = ρ g (ρ h x) from rfl]
  abel

private lemma move (z : D.Z1) (g : G) {a b : A} (hab : a * κ g = b)
    {x : B} (hx : Tiny p x) :
    ∃ y, Tiny p y ∧ ∀ m n, κ n = 1 → g * m = n * g → s.slot a (z m) = ρ m x - x →
      s.slot b (z n) = ρ n y - y := by
  refine ⟨s.step z g a x, (hx.map _).sub (s.tiny _ _), fun m n hn he eq ↦ ?_⟩
  have hm : κ m = 1 := by
    apply mul_left_cancel (a := κ g); rw [← map_mul, he, map_mul, hn, one_mul, mul_one]
  have e : s.step z m a x = x := by simp [step, hm, eq]
  have h₁ := s.step_mul z n g a x
  rw [← he, s.step_mul, e, hm, mul_one] at h₁
  set y := s.step z g a x
  change y = ρ n y - s.slot _ (z n) at h₁
  rw [hn, mul_one, hab] at h₁
  rw [eq_sub_iff_add_eq, add_comm]
  exact eq_sub_iff_add_eq.mp h₁

lemma dies_mul (z : D.Z1) (g : G) (a : A) (h : s.Dies z a) : s.Dies z (a * κ g) := by
  obtain ⟨x, hx, eq⟩ := h
  obtain ⟨y, hy, step⟩ := s.move z g (a := a) rfl hx
  exact ⟨y, hy, fun n hn ↦ step (g⁻¹ * n * g) n hn (by group) (eq _ (by simp [hn]))⟩

section Detect

variable [DiscreteTopology D] [CompactSpace G]

private lemma choose_lc (z : D.Z1) (h : ∀ a, s.Dies z a) :
    ∃ x : A → B, IsLocallyConstant x ∧ (∀ a, Tiny p (x a)) ∧
      ∀ a g, κ g = 1 → s.step z g a (x a) = x a := by
  let f (a : A) (g : G) := s.slot a (z g)
  have lc : IsLocallyConstant f :=
    lcCurry <| lcBind ((IsLocallyConstant.iff_continuous _).mpr
      (z.continuous.comp continuous_snd)) (fun d r ↦ s.slot r.1 d)
      (fun d ↦ (s.lc d).comp_continuous continuous_fst)
  let a' := Function.invFun f ∘ f
  choose x hx eq using h
  refine ⟨x ∘ a', lc.comp (x ∘ Function.invFun f), fun a ↦ hx _, fun a g hg ↦ ?_⟩
  rw [step, hg, mul_one]
  change ρ g (x (a' a)) - f a g = x (a' a)
  rw [show f a g = s.slot (a' a) (z g) from
    (congrFun (Function.invFun_eq (f := f) ⟨a, rfl⟩) g).symm, eq _ _ hg]
  abel

variable [CompactSpace A] [T2Space A] [TotallyDisconnectedSpace A] [SecondCountableTopology A]
  [IsTopologicalGroup A]

lemma detect (z : D.Z1) :
    H1.mk z = 0 ↔ ∀ a, s.Dies z a := by
  rw [CRep.H1.mk_eq_zero_iff]
  constructor
  · rintro ⟨d, rfl⟩ a
    exact ⟨s.slot a d, s.tiny _ _, fun g hg ↦ by simp [s.act, hg]⟩
  intro h
  obtain ⟨x, lc, tiny, fixed⟩ := s.choose_lc z h
  let S := A ⧸ κ.range
  have : IsClosed (κ.range : Set A) := (isCompact_range κ.continuous).isClosed
  obtain ⟨rep, -, right⟩ := exists_quot_section κ.range
  let q (r : S × G) := rep r.1 * κ r.2
  have onto : Surjective q := by
    intro a
    obtain ⟨g, hg⟩ := QuotientGroup.eq.mp (right (↑a))
    change κ g = _ at hg
    exact ⟨(↑a, g), by simp [q, hg]⟩
  have cont : Continuous q := by unfold q; fun_prop
  have quot := cont.isClosedMap.isQuotientMap cont onto
  let f (r : S × G) := s.step z r.2 (rep r.1) (x (rep r.1))
  have resp (r t) (e : q r = q t) : f r = f t := by
    have fst (u) : (↑(q u) : S) = u.1 :=
      (QuotientGroup.mk_mul_of_mem _ (show κ u.2 ∈ κ.range from ⟨u.2, rfl⟩)).trans (right _)
    rcases r with ⟨i, g⟩; rcases t with ⟨j, n⟩
    have ij : i = j := (fst (i, g)).symm.trans ((congrArg (fun a : A ↦ (↑a : S)) e).trans (fst _))
    subst j
    have gn : κ g = κ n := mul_left_cancel e
    have eq : κ (n⁻¹ * g) = 1 := by simp [gn]
    rw [show g = n * (n⁻¹ * g) by group]
    simp only [f, s.step_mul z n, fixed _ _ eq, eq, mul_one]
  choose lift hlift using onto
  let y := f ∘ lift
  have yq (r) : y (q r) = f r := resp _ _ (hlift _)
  have ylc : IsLocallyConstant y := by
    have lc' : IsLocallyConstant f :=
      (lcBind (lc.comp_continuous (rep.continuous.comp continuous_fst))
        (fun v r ↦ ρ r.2 v) (fun v ↦ (s.smooth v).comp_continuous continuous_snd)).sub <|
      lcBind ((IsLocallyConstant.iff_continuous _).mpr (z.continuous.comp continuous_snd))
        (fun d r ↦ s.slot (q r) d) (fun d ↦ (s.lc d).comp_continuous cont)
    intro t
    rw [← quot.isOpen_preimage, ← Set.preimage_comp, show y ∘ q = f from funext yq]
    exact lc' t
  have ty (a) : Tiny p (y a) := ((tiny _).map _).sub (s.tiny _ _)
  obtain ⟨d, hd⟩ := s.lift y ylc ty
  have hit (a g) : y (a * κ g) = s.step z g a (y a) := by
    obtain ⟨⟨i, n⟩, rfl⟩ := quot.surjective a
    rw [show q (i, n) * κ g = q (i, g * n) by simp [q, mul_assoc, mul_comm (κ g)], yq, yq]
    exact s.step_mul z g n _ _
  refine ⟨d, ?_⟩
  ext g
  refine s.ext fun a ↦ ?_
  have := hit (a / κ g) g
  rw [step, div_mul_cancel] at this
  simp [s.act, hd, this]

lemma detect_one (onto : Surjective κ) (z : D.Z1) :
    H1.mk z = 0 ↔ s.Dies z 1 := by
  rw [s.detect]
  refine ⟨(· 1), fun h a ↦ ?_⟩
  obtain ⟨g, rfl⟩ := onto a
  simpa using s.dies_mul z g 1 h

end Detect

/-- Surjectivity of restriction-and-evaluation on cocycles. -/
lemma build_one [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [T2Space A] [IsTopologicalGroup A] (onto : Surjective κ)
    (f : κ.ker → B) (lc : IsLocallyConstant f) (tiny : ∀ g, Tiny p (f g))
    (mul : ∀ g h : κ.ker, f (g * h) = f g + ρ g (f h)) :
    ∃ z : D.Z1, ∀ g : κ.ker, s.slot 1 (z g) = f g := by
  have quot := κ.continuous.isClosedMap.isQuotientMap κ.continuous onto
  have : CompactSpace A := onto.compactSpace κ.continuous
  have isOpen : IsOpenMap κ := by
    intro U hU
    rw [← quot.isOpen_preimage, isOpen_iff_mem_nhds]
    rintro x ⟨y, hy, he⟩
    have t : Tendsto (fun z ↦ y * x⁻¹ * z) (𝓝 x) (𝓝 y) := by
      simpa using (show Continuous (fun z ↦ y * x⁻¹ * z) by fun_prop).tendsto x
    filter_upwards [t (hU.mem_nhds hy)] with z hz
    exact ⟨_, hz, by simp [he]⟩
  obtain ⟨t, ht⟩ := exists_profinite_section κ.continuous isOpen onto
  change ∀ y, κ (t y) = y at ht
  let r (a) := (t 1)⁻¹ * t a
  have r1 : r 1 = 1 := inv_mul_cancel _
  have hr (a) : κ (r a) = a := by simp [r, ht]
  let k (g : G) (a : A) : κ.ker :=
    ⟨(r a)⁻¹ * g * r (a / κ g), by
      change κ _ = _
      rw [map_mul, map_mul, map_inv, hr, hr, mul_assoc, mul_div_cancel, inv_mul_cancel]⟩
  let f' (g a) := ρ (r a) (f (k g a))
  have cont : Continuous r := continuous_const.mul t.continuous
  have ck : Continuous (fun m : G × A ↦ k m.1 m.2) := by unfold k; fun_prop
  have lc' : IsLocallyConstant fun m : G × A ↦ f' m.1 m.2 :=
    lcBind (lc.comp_continuous ck) _ fun v ↦ (s.smooth v).comp_continuous (cont.comp continuous_snd)
  have mul' (g h a) : f' (g * h) a = f' g a + ρ g (f' h (a / κ g)) := by
    have e : k (g * h) a = k g a * k h (a / κ g) := Subtype.ext (by
      change (r _)⁻¹ * _ * _ = ((r _)⁻¹ * _ * _) * ((r _)⁻¹ * _ * _)
      simp [mul_assoc, div_eq_mul_inv, mul_comm (κ h)⁻¹ (κ g)⁻¹])
    unfold f'
    rw [e, mul, map_add]
    have a' : ρ (r a) * ρ (k g a) = ρ g * ρ (r (a / κ g)) := by
      rw [← map_mul, ← map_mul]; simp [k, mul_assoc]
    exact congrArg (_ + ·) (DFunLike.congr_fun a' _)
  obtain ⟨z, hz⟩ := s.build f' lc' (fun g a ↦ (tiny _).map _) mul'
  refine ⟨z, fun g ↦ ?_⟩
  have e : k g 1 = g := Subtype.ext (by simp [k, show κ g = _ from g.2, r1])
  simpa [f', r1, e] using hz g 1

lemma detect_local [CompactSpace A] [T2Space A] [TotallyDisconnectedSpace A]
    [SecondCountableTopology A] [IsTopologicalGroup A] [DiscreteTopology D]
    {H : Type} [Group H] [TopologicalSpace H] [CompactSpace H]
    (onto : Surjective κ) (φ : H →ₜ* G) (z : D.Z1) :
    D.restH1 φ (H1.mk z) = 0 ↔
    ∀ g : G, ∃ x, Tiny p x ∧ ∀ n : G, κ n = 1 → g * n * g⁻¹ ∈ φ.range →
      s.slot 1 (z n) = ρ n x - x := by
  change H1.mk (D.restZ1 φ z) = _ ↔ _
  rw [(s.restrict φ).detect]
  constructor
  · intro h g
    obtain ⟨x, hx, eq⟩ := h (κ g)
    obtain ⟨y, hy, step⟩ := s.move z g⁻¹ (show κ g * κ _ = 1 by simp) hx
    refine ⟨y, hy, ?_⟩
    rintro n hn ⟨u, (hu : φ u = _)⟩
    exact step (φ u) n hn (by rw [hu]; group) (eq u (show κ (φ u) = 1 by simp [hu, hn]))
  intro h a
  obtain ⟨g, rfl⟩ := onto a
  obtain ⟨x, hx, eq⟩ := h g
  obtain ⟨y, hy, step⟩ := s.move z g (one_mul _) hx
  refine ⟨y, hy, fun u (hu : κ (φ u) = 1) ↦ ?_⟩
  exact step (g⁻¹ * φ u * g) (φ u) hu (by group) (eq _ (by simp [hu])
    ⟨u, by change φ u = _; group⟩)

end Slots

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur.Coef
