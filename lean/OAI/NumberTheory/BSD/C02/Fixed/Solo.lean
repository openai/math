module

public import OAI.NumberTheory.BSD.C02.Fixed.Separates
public import OAI.NumberTheory.BSD.C02.Assign.Result

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02.Fixed

open HeckeWeil AR G Assign BSD.Sep

variable {I Site : Type} {C : Catalog Site}

/-- Common origins solving the separation problem. -/
def Proposal {P : Type} [Fintype P] {ν : P → ℝ} [Nonempty I]
    (s : Schedule) (M : Sync.Mesh ν)
    (W : M.Ω → RowWeb I C) [∀ ω, (W ω).TrayData] (common : CommonPred W) : Prop :=
  ∃ (L : C.kind → Slot) (Y : ∀ k ω, W ω (.single k) (L k).row),
    (∀ k, common (Y k)) ∧
    ∀ (ρ : Roster I) (test : TestPred W) (vow : VowPred W)
      (D : Sync.Persona M (palette C ρ)) (r),
      TestLaws W ρ test → Issued W common test vow L Y D r → D.Separates s

/-! ## Single-leg problem -/

section Repetition
variable (U : RowWeb I C) [U.TrayData] {R : Rack C} {A : Row I} {D : Slot}

/-- Repeat a row point to test on gates. -/
def reps (K : Slot) (x : U R (D.row * A)) : U R ((K*D).row * A) :=
  U.reindex (Row.prodAssoc K.row D.row A).symm (U.diag K x)

/-- Displacement as tested on a row point. -/
def disp (g : Gate D) (x : U R (D.row * A)) : ℝ :=
  dist (reps U g.k x) (U.mix (g.k * D) g.glq (reps U g.k x))
end Repetition

section Ray
variable {Ω : Type*} (W : Ω → RowWeb I C) [∀ ω, (W ω).TrayData]
variable (common : CommonPred W) {R : Rack C} {A : Slot}

abbrev Profile (R : Rack C) (A : Slot) := ∀ ω, W ω R A.row

/-- A family of paths of row points. -/
abbrev Roads (R : Rack C) (A : Slot) := ∀ ω, ℝ → W ω R A.row

/-- Literal test at zero. -/
def Light (p : Roads W 1 A) : Prop :=
  (∀ (ρ : Roster I) (test : TestPred W), TestLaws W ρ test → test p) ∧
  (∀ t, common (fun ω => p ω t))

/-- A ray, from the specified root and in a literal direction. -/
structure Lamp (x : Profile W R A) (y : Roads W R A) : Prop where
  start (ω) : y ω 0 = x ω
  isRay (ω) : IsRay (y ω)
  lit : ∃ p : Roads W 1 A, Light W common p ∧
    ∀ ω, ∃ b, ∀ t : ℝ, 0 ≤ t →
      dist (y ω t) ((W ω).pad R (p ω t)) ≤ b

/-- Finite join of rays (our constructions only specify paths for nonnegative time). -/
def Glow (x : Profile W R A) (y : Roads W R A) : Prop :=
  ∃ (J : Slot) (f : J → Roads W R A), (∀ j, Lamp W common x (f j)) ∧
    ∀ ω (t : ℝ), 0 ≤ t →
      Finset.univ.sup' Finset.univ_nonempty (fun j => f j ω t) = y ω t

def dup (K : Slot) (x : Profile W R A) : Profile W R (K*A) :=
  fun ω => (W ω).diag K (x ω)

/-- Separation witness for one layout/request. -/
def Spark (s : Schedule) (r : Sep.Request) (Y : Profile W R A) : Prop :=
  common Y ∧
  ∃ f : Roads W R (r.D*A), Glow W common (dup W r.D Y) f ∧
    ∀ ω (t : ℝ), 0 < t → t ≤ 1 →
      let x := (W ω).diag r.D (Y ω)
      shift x (-s.K * t) ≤ f ω t ∧ f ω t ≤ shift x (s.K * t) ∧
      1 / s.K * t ≤ disp (W ω) (Gate.swap r.D) (f ω t) ∧
      ∀ i, disp (W ω) (r.gate i) (f ω t) ≤ s.K * (r.ε + (r.gate i).err) * t

end Ray

/-! ## Transfer through assignments -/

variable [Nonempty I] {ρ : Roster I}
variable {L : C.kind → Slot}

section Single

variable {W : RowWeb I C} [W.TrayData]
variable {U : Web (palette C ρ)} [Lat U] [Blocks U]
variable {Y : ∀ k, W (.single k) (L k).row}
variable (r : Reads W U L Y) (k : C.kind) (K : Slot)

theorem solo_le (x y : U ((palette C ρ).copy K.slots ▣ twig ρ k)) :
    r.solo k K x ≤ r.solo k K y ↔ x ≤ y := by
  rw [← sup_eq_right, ← r.solo_sup, (r.solo k K).injective.eq_iff, sup_eq_right]

theorem solo_sup' (J : Slot) (f : J → U ((palette C ρ).copy K.slots ▣ twig ρ k)) :
    r.solo k K (Finset.univ.sup' Finset.univ_nonempty f) =
      Finset.univ.sup' Finset.univ_nonempty (fun j => r.solo k K (f j)) := by
  apply eq_of_forall_ge_iff
  intro y
  obtain ⟨y, rfl⟩ := (r.solo k K).surjective y
  simp only [solo_le, Finset.sup'_le_iff]

theorem solo_disp (g : Gate K) (x : U ((palette C ρ).copy K.slots ▣ twig ρ k)) :
    g.mDisp x = disp W g (r.solo k K x) := by
  have e : r.solo k (g.k*K) (g.mReps x) = reps W g.k (r.solo k K x) :=
    r.solo_block k g.k K (fun _ => x)
  rw [Gate.mDisp, disp, ← e, ← r.solo_mix, IsometryEquiv.dist_eq]
  rfl

theorem exists_tits_solo (f : ℝ → W (.single k) (K.row * (L k).row))
    (hz : f 0 = W.diag K (Y k)) (hr : IsRay f) :
    ∃ g : Tits (U ((palette C ρ).copy K.slots ▣ twig ρ k)), ∀ t : ℝ, 0 ≤ t → r.solo k K (g t) = f t := by
  let e := r.solo k K
  refine ⟨⟨fun t => e.symm (f (max t 0)), ?_, ?_⟩, ?_⟩
  · intro s t hs ht
    simp only [e.symm.dist_eq, max_eq_left hs, max_eq_left ht, max_self,
      max_eq_left (show (0 : ℝ) ≤ 1 from zero_le_one)]
    exact hr hs ht
  · intro s hs
    rw [max_eq_right hs, hz, ← r.solo_zero, e.symm_apply_apply]
  · intro t ht
    change e (e.symm _) = _
    rw [max_eq_left ht, e.apply_symm_apply]

end Single

variable {P : Type} [Fintype P] {ν : P → ℝ} {M : Sync.Mesh ν}
variable {W : M.Ω → RowWeb I C} [∀ ω, (W ω).TrayData]
variable {common : CommonPred W} {test : TestPred W} {vow : VowPred W}
variable {Y : ∀ k ω, W ω (.single k) (L k).row}
variable {D : Sync.Persona M (palette C ρ)}
variable {r : ∀ ω, Reads (W ω) (D.W ω) L (fun k => Y k ω)}

theorem lamp_quote (ht : TestLaws W ρ test) (hi : Issued W common test vow L Y D r)
    {k} (K : Slot) {f : Roads W (.single k) (K*L k)}
    (hf : Lamp W common (dup W K (Y k)) f) :
    ∃ g : D.Family ((palette C ρ).copy K.slots ▣ twig ρ k),
      D.Quote g 0 ∧ ∀ ω (t : ℝ), 0 ≤ t → (r ω).solo k K (g ω t) = f ω t := by
  choose g hg using fun ω =>
    exists_tits_solo (r ω) k K (f ω) (hf.start ω) (hf.isRay ω)
  obtain ⟨p, hp, bd⟩ := hf.lit
  refine ⟨g, hi.solo k K g p (hp.1 _ _ ht) hp.2 ?_, hg⟩
  intro ω
  obtain ⟨b, hb⟩ := bd ω
  exact ⟨b, fun t h => by rw [hg ω t h]; exact hb t h⟩

theorem separates {s : Schedule} (leg : s.Leg → C.kind)
    (hs : ∀ e, Spark W common s e.req (Y (leg e)))
    (ht : TestLaws W ρ test) (hi : Issued W common test vow L Y D r) :
    D.Separates s := by
  intro e
  obtain ⟨f, glow, hf⟩ := (hs e).2
  obtain ⟨J, a, ha, hf'⟩ := glow
  choose g quote pg using fun j => lamp_quote ht hi e.D (ha j)
  refine ⟨twig ρ (leg e), J, g, quote, ?_⟩
  intro ω t h h1 y
  have eq : (r ω).solo (leg e) e.D y = f ω t := by
    unfold y
    rw [solo_sup', ← hf' ω t h.le]
    simp only [pg _ _ _ h.le]
  rw [← solo_le (r ω) (leg e) e.D, ← solo_le (r ω) (leg e) e.D y _,
      (r ω).solo_shift, (r ω).solo_shift, (r ω).solo_zero,
      solo_disp (r ω) (leg e) e.D, eq]
  obtain ⟨l,u,v,b⟩ := hf ω t h h1
  refine ⟨l,u,v, fun i => ?_⟩
  rw [solo_disp (r ω) (leg e) e.D, eq]
  exact b i

theorem proposal {s : Schedule} {z : Store s}
    {W : M.Ω → RowWeb I z.cat} [∀ ω, (W ω).TrayData]
    {common : CommonPred W}
    (h : ∀ e : s.Leg, ∃ (A : Slot) (y : Profile W (z.single e) A),
      Spark W common s e.req y) :
    Proposal s M W common := by
  choose L Y hy using h
  exact ⟨L, Y, fun k => (hy k).1, fun _ _ _ _ _ => separates (fun e => e) hy⟩

end OAI.NumberTheory.BSD.C02.Fixed
