module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchStrong
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchModelAF

/-!
# Smooth AF (§2 data; §21)

`AF` bundles a Smooth AF datum (with its ADM energy), restricted
to the open part of positive energy. Full relative topology there;
no symmetry, analyticity or exact end condition. All orders at once.
`AF.API` provides:

* ADM four-momentum;
* characterization of convergence; first countability;
* inclusion of the Fine class into this class;
* local smooth convergence;
* compact changes;
* comparison with Strong (zero boost) and Wide.

See also `AF.dilate` (in `AF.Proof`) for constant changes of length.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse

set_option autoImplicit false
noncomputable section
open SmoothBranching

open Set Filter
open scoped Topology ContDiff Matrix.Norms.Elementwise

section
namespace BlackHoleFormation.Joint

/-- Leading pair. Smooth cutoff is 0 on the unit ball and 1 outside
the ball of radius 2. -/
def AF.linear (m : ℝ) : Data := fun x =>
  ((1 + 2 * m / rad x * Real.smoothTransition (rad x - 1)) • 1, 0)

/-- Smooth AF, positive energy. -/
structure AF where
  m : ℝ
  d : Data
  vac : d.SmoothVac
  pos : 0 < m
  finite (j : ℕ) : strongSq j (d - AF.linear m) < ⊤

namespace AF

variable {ι : Type} {l : Filter ι} {q : ι → AF} {p : AF}

theorem ext (p q : AF) (hm : p.m = q.m) (hd : p.d = q.d) : p = q := by
  cases p; cases q
  congr

def rem (p : AF) : Data := p.d - linear p.m

/-- Basic neighborhoods test energy and differences of remainders. -/
def around (p : AF) : Filter AF :=
  comap m (𝓝 p.m) ⊓ ⨅ j, comap (fun q => strongSq j (q.rem - p.rem)) (𝓝 0)

instance : TopologicalSpace AF := .mkOfNhds around

/-- Fine seminorm on a remainder bounded by C: weighted sup through
order j (including on compact sets). Also used on differences of remainders. -/
def Symbol (j : ℕ) (d : Data) (C : ℝ) : Prop :=
  ∀ i ≤ j, ∀ x,
    (1 + rad x) ^ (1.6 + (i : ℝ)) * ‖iteratedFDeriv ℝ i d.h x‖ ≤ C ∧
    (1 + rad x) ^ (2.6 + (i : ℝ)) * ‖iteratedFDeriv ℝ i d.k x‖ ≤ C

class API : Prop where
  nhds_eq (p : AF) : 𝓝 p = around p
  adm (p : AF) : p.d.HasADM (tx p.m 0)

  metric_lower (p : AF) {c : ℝ} : c < 1 →
    ∀ᶠ q in 𝓝 p, ∀ x v, c * bil (p.d.h x) v v ≤ bil (q.d.h x) v v

  tendsC {ι : Type} {l : Filter ι} {q : ι → AF} {p : AF} :
    Tendsto q l (𝓝 p) → ∀ x, TendsCAt ∞ l (fun i => (q i).d) p.d x

  /- Compact modifications, including across perturbations. -/
  finite_of_eq (p : AF) {d : Data} {R : ℝ} :
    d.SmoothVac → (∀ x, R ≤ rad x → d x = p.d x) →
    ∀ j, strongSq j (d - linear p.m) < ⊤
  tendsto_of_eq {ι : Type} {l : Filter ι} {q q' : ι → AF} {p p' : AF} {R : ℝ} :
    Tendsto q l (𝓝 p) → (∀ x, TendsCAt ∞ l (fun i => (q' i).d) p'.d x) →
    (∀ᶠ i in l, ∀ x, R ≤ rad x → (q' i).d x = (q i).d x) →
    Tendsto q' l (𝓝 p')

  /- Fine inclusion. In particular any Smooth AF neighborhood
  gives a Fine neighborhood at Fine data. -/
  static_fine {d : Data} {m R : ℝ} : d.StaticEnd m R → d.Fine m
  fine_symbol {d : Data} {m : ℝ} :
    d.SmoothVac → (d.Fine m ↔ ∀ j, ∃ C, Symbol j (d - linear m) C)
  fine_finite {d : Data} {m : ℝ} :
    d.SmoothVac → d.Fine m → ∀ j, strongSq j (d - linear m) < ⊤
  tendsto_of_symbol {ι : Type} {l : Filter ι} {q : ι → AF} {p : AF} :
    Tendsto (fun i => (q i).m) l (𝓝 p.m) →
    (∀ j ε, 0 < ε → ∀ᶠ i in l, Symbol j ((q i).rem - p.rem) ε) → Tendsto q l (𝓝 p)

  /- Strong (zero boost) equivalence. -/
  strong (p : AF) (j : ℕ) : Strong j p.m 0 p.d
  finite_of_strong {d : Data} {m : ℝ} :
    (∀ j, Strong j m 0 d) → ∀ j, strongSq j (d - linear m) < ⊤
  tendsto_strong {ι : Type} {l : Filter ι} {q : ι → AF} {p : AF} :
    Tendsto q l (𝓝 p) ↔ Tendsto (fun i => (q i).m) l (𝓝 p.m) ∧
    ∀ j, Tendsto (fun i => strongSq j (((q i).d - Strong.model (q i).m 0) -
      (p.d - Strong.model p.m 0))) l (𝓝 0)

  wide (p : AF) (j : ℕ) : Wide j p.d
  tendsto_wide {ι : Type} {l : Filter ι} {q : ι → AF} {p : AF} :
    Tendsto q l (𝓝 p) → ∀ j, Tendsto (fun i => wideSq j ((q i).d - p.d)) l (𝓝 0)

  m_eq {p q : AF} {R : ℝ} (he : ∀ x, R ≤ rad x → p.d x = q.d x) : p.m = q.m
  isOpen_strong {j : ℕ} {s} (hs : StrongOpen j s) :
    IsOpen {p : AF | (p.m, 0, p.d) ∈ s}

  /- Unbundled tests (the space formalized here stays in the open sector m>0). -/
  ball {p : AF} {s : Set AF} : s ∈ 𝓝 p → ∃ j, ∃ δ : ℝ, 0 < δ ∧ ∃ ε > 0,
    ∀ d : Data, d.SmoothVac → ∀ m, (∀ k, strongSq k (d - linear m) < ⊤) →
      |m - p.m| < δ → strongSq j ((d - linear m) - p.rem) < ε →
      ∃ q ∈ s, q.d = d ∧ q.m = m
  fine_ball {p : AF} {s : Set AF} : s ∈ 𝓝 p → ∃ j, ∃ δ : ℝ, 0 < δ ∧ ∃ ε > 0,
    ∀ d : Data, d.SmoothVac → ∀ m, d.Fine m →
      |m - p.m| < δ → Symbol j ((d - linear m) - p.rem) ε →
      ∃ q ∈ s, q.d = d ∧ q.m = m
  unique_m (p : AF) {m : ℝ} :
    (∀ j, strongSq j (p.d - linear m) < ⊤) → m = p.m

export API (nhds_eq adm metric_lower tendsC finite_of_eq tendsto_of_eq static_fine fine_symbol
  fine_finite tendsto_of_symbol strong finite_of_strong tendsto_strong wide tendsto_wide
  m_eq isOpen_strong ball fine_ball unique_m)

lemma around_iff : Tendsto q l (around p) ↔ Tendsto (fun i => (q i).m) l (𝓝 p.m) ∧
    ∀ j, Tendsto (fun i => strongSq j ((q i).rem - p.rem)) l (𝓝 0) := by
  simp only [around, tendsto_inf, tendsto_iInf, tendsto_comap_iff]
  rfl

variable [API]

instance : FirstCountableTopology AF where
  nhds_generated_countable p := by rw [nhds_eq]; unfold around; infer_instance

theorem tendsto_iff : Tendsto q l (𝓝 p) ↔ Tendsto (fun i => (q i).m) l (𝓝 p.m) ∧
    ∀ j, Tendsto (fun i => strongSq j ((q i).rem - p.rem)) l (𝓝 0) := by
  rw [nhds_eq, around_iff]

theorem continuous_m : Continuous m :=
  continuous_iff_continuousAt.mpr fun _ => (tendsto_iff.mp tendsto_id).1

def ofFine {d : Data} {m : ℝ} (hd : d.SmoothVac) (hm : 0 < m) (hf : d.Fine m) : AF :=
  ⟨m, d, hd, hm, fine_finite hd hf⟩

def static {d : Data} {m R : ℝ} (hd : d.SmoothVac) (hm : 0 < m)
    (hs : d.StaticEnd m R) : AF := ofFine hd hm (static_fine hs)

def change (p : AF) {d : Data} {R : ℝ} (hd : d.SmoothVac)
    (he : ∀ x, R ≤ rad x → d x = p.d x) : AF :=
  ⟨p.m, d, hd, p.pos, p.finite_of_eq hd he⟩

theorem d_injective : Function.Injective d := by
  intro p q he
  exact ext _ _ (m_eq (R := 0) (fun x _ => congrFun he x)) he

theorem isOpen_wide {j : ℕ} {s : Set Data} (hs : WideOpen j s) :
    IsOpen {p : AF | p.d ∈ s} := by
  refine isOpen_iff_mem_nhds.mpr fun p hp => ?_
  obtain ⟨ε, hε, hs⟩ := hs.isOpen p.d hp
  have h := tendsto_wide (tendsto_id (α := AF) (x := 𝓝 p)) j
  exact (h.eventually (gt_mem_nhds hε)).mono fun q hq => hs _ (q.wide _) hq

end AF

end BlackHoleFormation.Joint
end

theorem BlackHoleFormation.Joint.AF.compact_outside {K : Set (V 3)} (hK : IsCompact K) :
    ∃ R, ∀ x, R ≤ rad x → x ∈ Kᶜ := by
  obtain ⟨r, hr⟩ := hK.bddAbove_image continuous_rad.continuousOn
  exact ⟨r + 1, fun x hx hx' =>
    not_le.mpr ((lt_add_one r).trans_le hx) (hr (mem_image_of_mem rad hx'))⟩

theorem SmoothBranching.Data.Fine.congr {m R : ℝ} {d d' : Data} (h : d.Fine m)
    (he : ∀ x, R ≤ rad x → d' x = d x) : d'.Fine m := by
  let f (t : Data) := fun x => t.h x - (1 + 2 * m / rad x) • 1
  intro j
  obtain ⟨C, r, hr⟩ := h j
  refine ⟨C, max r (R + 1), fun x hx => ?_⟩
  have hR := (lt_add_one R).trans_le ((le_max_right _ _).trans hx)
  have e : d' =ᶠ[𝓝 x] d := ((continuous_rad.tendsto x).eventually
    (le_mem_nhds hR)).mono fun y hy => he y hy
  have e1 : f d' =ᶠ[𝓝 x] f d :=
    e.mono fun _ hy => congrArg₂ (· - ·) (congrArg Prod.fst hy) rfl
  have e2 : d'.k =ᶠ[𝓝 x] d.k := e.mono fun _ hy => congrArg Prod.snd hy
  dsimp only [f] at e1
  rw [(e1.iteratedFDeriv ℝ j).eq_of_nhds, (e2.iteratedFDeriv ℝ j).eq_of_nhds]
  exact hr x ((le_max_left _ _).trans hx)

end

end OAI.MathematicalPhysics.VacuumCollapse
