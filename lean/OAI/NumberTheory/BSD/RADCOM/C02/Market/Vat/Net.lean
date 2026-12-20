module
public import OAI.NumberTheory.BSD.RADCOM.C02.Market.Vat.Tour
public import OAI.NumberTheory.BSD.RADCOM.C02.Market.Vat.Frost
public import OAI.NumberTheory.BSD.RADCOM.C02.Market.Buckets

/-!
# Evaluating traces

Install the jar in panel environments via burners; resulting
tape costs calculated by scored net prices. Also explicit forms
of the jar in NA and archimedean cases.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Rostrum.Winery

open OAI.NumberTheory.RankCircuits Aero XCfg
open Filter Topology

open Corner OAI.NumberTheory.Transcendence.Tensor ScoreSector Bose OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped Classical

variable {K U L S X α : Type} [Field K] [Field U] [Field L] {D : Deck} {t : ℕ+}

namespace Burner

variable [Finite X] [Fintype α]
variable (N : Layout S X) {w : X → ℝ} (hw : N.IsScore w) (a : X → α → U)

lemma cost_na {v : AbsoluteValue L ℝ} {W : Finset S → ℝ} (p : Price W v) (σ : U →+* L) :
    cost ((na (sectorMarket p) σ).burn N hw a) =
      let T := fun x => ∑ i, a x i
      if T = 0 then (⊥:EReal) else (p.sector N w (σ ∘ T)).toReal := by
  rw [na_burn]
  apply (cost_mint' _).trans
  let T := fun x => ∑ i, a x i
  have h : (fun x => ∑ i, σ (a x i)) = σ ∘ T := by ext; simp [T]
  change p.sector N w (fun x => ∑ i, σ (a x i)) =
    if T = 0 then (⊥:EReal) else (p.sector N w (σ ∘ T)).toReal
  rw [h]
  have u : p.sector N w (σ ∘ T) = ⊥ ↔ T = 0 := by
    rw [p.sector_eq_bot]
    simp [funext_iff]
  split
  · exact u.mpr ‹_›
  · exact (EReal.coe_toReal (p.sector_ne_top _ _ _) (mt u.mp ‹_›)).symm

lemma cost_arch (p : ArchPrice S t) (σ : U →+* ℂ) :
    cost ((arch p σ).burn N hw a) =
      let T := fun x => ∑ i, a x i
      if T = 0 then (⊥:EReal) else p.real N (fun x => Real.exp (t*w x) * σ (T x)) := by
  rw [arch_burn]
  apply (cost_post ..).trans
  let e (x) := (Real.exp (t*w x) : ℂ)
  let T := fun x => ∑ i, a x i
  let v (x) := e x * σ (T x)
  have h : (fun x => ∑ i, e x * σ (a x i)) = v := by ext; simp [v,T, Finset.mul_sum]
  change embedBot (p.val N (fun x => ∑ i, e x * σ (a x i))) = if T = 0 then (⊥:EReal) else p.real N v
  rw [h]
  have u : v = 0 ↔ T = 0 := by simp [funext_iff, v, e]
  split
  · rw [u.mpr ‹_›, p.val_zero]; rfl
  · rw [p.val_eq_real _ (mt u.mp ‹_›)]; rfl

def Bounded (b : Burner U S) : Prop :=
  ∀ {X α : Type} [Finite X] [Fintype α] (N : Layout S X) {w} (hw : N.IsScore w)
    (a : X → α → U),
    cost (b.burn N hw a) ≠ ⊤

lemma bounded_na {v : AbsoluteValue L ℝ} {W : Finset S → ℝ} (p : Price W v) (σ : U →+* L) :
    (na (sectorMarket p) σ).Bounded := by
  intro _ _ _ _ _ _ _ _
  simp only [cost_na]
  split <;> simp

lemma bounded_arch (p : ArchPrice S t) (σ : U →+* ℂ) : (arch p σ).Bounded := by
  intro _ _ _ _ _ _ _ _
  simp only [cost_arch]
  split <;> simp

end Burner

lemma press_good [NumberField K] (p : Press K U) (M : Mesh) {n} (hn : 0 < n)
    (t : ℕ+) {b : Burner U D.S.Site} (hb : b.Bounded) :
    (p.jar M n t b).Good := by
  refine ⟨hn, ?_⟩
  intro α _ _ x u hu
  obtain ⟨_,_,_,h⟩ := p.tour_static (θ:=0) (H:=False) (M:=M) (n:=n) False.elim x
  obtain ⟨A,_,e,_⟩ := h t b (hereAt mid) u (by simpa [hereAt])
  let := Fintype.ofFinite α
  exact e ▸ hb _ _ _

variable (K) in
def purePress : Press K K := Press.truePress (.id _)

lemma honestPure : (purePress K).Honest := Press.honestTrue _

private lemma jar_agree {P : Market D.S.Site L} (a b : Jar K D P)
    (h : a.σ = b.σ) (hm : a.M = b.M) (hn : a.n = b.n) (ht : a.t = b.t)
    (he : ∀ q c s j, a.cast.fire q c s j = b.cast.fire q c s j) : a = b := by
  cases a with
  | mk _ _ _ _ ca =>
    cases b with
    | mk _ _ _ _ cb =>
      cases ca; cases cb
      simp only [Jar.mk.injEq,Casting.mk.injEq]
      exact ⟨h,hm,hn,ht,by funext q c s j; exact he q c s j⟩

section

variable (d : Aero.Inner K L) (M : Mesh) (n : ℕ) (i : d.State D.S)

def naJar : Jar K D (d.market i) :=
  ⟨d.σ,M,n,⟨i.t,i.pos⟩, castNA d i⟩

lemma naJar_eq :
    naJar d M n i =
      (purePress K).jar M n ⟨i.t,i.pos⟩ (Burner.na (d.market i) d.σ) := by
  refine jar_agree _ _ rfl rfl rfl rfl ?_
  intro q c s j
  simp only [naJar, castNA, Press.jar, Press.cast, Burner.na_burn]
  rfl

lemma naJar_good [NumberField K] (hn : 0 < n) : (naJar d M n i).Good := by
  rw [naJar_eq]
  exact press_good _ _ hn _ (Burner.bounded_na (d.price i) _)

end

section

variable (p : Press K ℂ) (r : Burner.ArchPrice D.S.Site t) (M : Mesh) (n : ℕ) (σ : Arch K)

/-- Explicit casting on an arch burner. -/
def Press.archCast : Casting K D (plain r) where
  fire q c s j :=
    let h := q.q.hit j
    h.card.arch (plain r) t (p.Z q j t) (h.sym ∘ Prod.snd)
      (put D c s h.col) (put D c s h.row) s

lemma Press.archCast_eq :
    p.archCast r = p.cast t (Burner.arch r (.id ℂ)) := by
  simp only [archCast, cast, Burner.arch_burn]
  rfl

def archJar : Jar K D (plain r) :=
  ⟨σ,M,n,t,(Press.truePress σ).archCast r⟩

lemma archJar_eq :
    archJar r M n σ = (purePress K).jar M n t (Burner.arch r σ) := by
  refine jar_agree _ _ rfl rfl rfl rfl ?_
  intro q c s j
  simp only [archJar, Press.archCast, Press.jar, Press.cast, Burner.arch_burn]
  rfl

lemma archJar_complex :
    archJar r M n σ = (Press.truePress σ).jar M n t (Burner.arch r (.id ℂ)) := by
  rw [archJar, Press.archCast_eq]
  rfl

lemma archJar_good [NumberField K] (hn : 0 < n) : (archJar r M n σ).Good := by
  rw [archJar_eq]
  exact press_good _ _ hn _ (Burner.bounded_arch _ _)

end

variable [NumberField K] {B : TPM.Board D K} {v : Flavor K}

def burner (p : B.Panel v t) : Burner K D.S.Site :=
  match v, p with
  | .cold, p => .na ((Inner.cold B.σ₀).market p.state) B.σ₀
  | .fin v, p => .na ((Inner.fin v.2).market p.state) v.2
  | .arch σ, p => .arch p.price σ

lemma cost_burner [Finite X] [Fintype α] (p : B.Panel v t)
    (N : Layout D.S.Site X) {w} (hw : N.IsScore w) (a : X → α → K) :
    cost ((burner p).burn N hw a) =
      let T := fun x => ∑ i, a x i
      if T = 0 then (⊥:EReal) else p.net N w T := by
  cases v with
  | cold => exact Burner.cost_na N hw a ((Inner.cold B.σ₀).price p.state) _
  | fin v => exact Burner.cost_na N hw a ((Inner.fin v.2).price p.state) _
  | arch σ => exact Burner.cost_arch N hw a p.price _

lemma burner_bounded (p : B.Panel v t) : (burner p).Bounded := by
  intro _ _ _ _ _ _ _ _
  simp only [cost_burner]
  split <;> simp

abbrev panelJar (M : Mesh) (n : ℕ) (p : B.Panel v t) :=
  (purePress K).jar M n t (burner p)

lemma panel_good (M : Mesh) {n : ℕ} (hn : 0 < n) (p : B.Panel v t) : (panelJar M n p).Good :=
  press_good _ _ hn _ (burner_bounded p)

variable [Finite α] (M : Mesh) (n : ℕ)

def high (p : B.Panel v t) (x : XCfg D.S K α) :=
  (panelJar M n p).peak x

lemma high_cold (p : B.Panel .cold t) (x : XCfg D.S K α) :
    high M n p x = (naJar (Inner.cold B.σ₀) M n p.state).peak x := by rw [naJar_eq]; rfl

lemma high_fin {v : FinPlace K} (p : B.Panel (.fin v) t) (x : XCfg D.S K α) :
    high M n p x = (naJar (Inner.fin v.2) M n p.state).peak x := by rw [naJar_eq]; rfl

lemma high_arch {σ : Arch K} (p : B.Panel (.arch σ) t) (x : XCfg D.S K α) :
    high M n p x = (archJar p.price M n σ).peak x := by rw [archJar_eq]; rfl

end OAI.NumberTheory.BSD.RADCOM.Rostrum.Winery
