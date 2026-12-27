module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Cove
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort.Port
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Basin
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Long.Setting.Bridge

/-!
# The long-window fleet

With `d : Port`, we also need stars slightly beyond the normal
span `5*T` for a padding argument. Thus `d.haven B` allowing
`20*T`. The usual cove at `5*T` is `d.cove B`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort.Port

open P5.Long _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable (d : Port) (B : Basin)

abbrev setting : Setting := B.long d.toHorizon

@[instance_reducible] def haven : Cove B where
  h := 20*d.T
  S := d.S
  spaced := d.spaced
  guarded := d.guarded
  M := Job
  paddle := d.paddleAt B.width
  allowed j := d.paddle_allowed _ j d.spaced'

lemma span_le : 5*d.T ≤ (d.haven B).h := by
  change _ ≤ 20*d.T; linarith [d.one_le]

@[instance_reducible] def cove : Cove B := (d.haven B).narrow (d.span_le B)

lemma cove_le : (d.cove B).domain ≤ (d.haven B).domain :=
  (d.haven B).narrow_le _

lemma cove_domain : (d.cove B).domain = (d.setting B).domain := rfl

lemma cove_W : (d.cove B).W = (d.setting B).W := rfl

@[instance_reducible] def design : Design :=
  ⟨d.P,(by
    obtain ⟨l,r⟩ := d.endpoint_ratio
    exact ⟨lt_of_lt_of_le (by norm_num) l,r⟩)⟩

@[instance_reducible] def fleet : Fleet B where
  d := d.design
  S := d.S
  spaced := d.spaced'
  guarded := d.guarded
  M := Job
  paddle := d.paddleAt B.width
  allowed := (d.haven B).allowed
  bridge := (d.setting B).bridge
  quality := (d.setting B).bridge_quality
  valid := fun l => (d.setting B).bridge_valid l

lemma fleet_cove : (d.fleet B).cove = d.cove B := rfl

lemma fleet_cell (n : ℤ) (i : Rope.Center n) :
    (d.fleet B).cell 0 n i = (d.setting B).cell n i := rfl

/-- Open places size bound. -/
lemma open_bound (p : Place ℚ) (hp : p ∈ opens d.S) :
    p.size ≤ Real.exp (160*d.T) := by
  cases p with
  | finite p =>
    have he := d.cost p ((finite_mem_opens p).mp hp)
    exact (Real.log_le_iff_le_exp (by exact_mod_cast p.property.pos)).mp he
  | infinite =>
    simp only [Place.size_infinite, Nat.cast_one]
    exact Real.one_le_exp (by linarith [d.one_le])

variable {I : Type} {v : I → ℝ} {d : I → Port}

lemma places (hd : Lin v (fun i => (d i).T)) :
    Wide.BasicSet (fun p => p.size) v (fun i => opens (d i).S) :=
  .of_bound (hd.const_mul 160).exp (fun i => (d i).open_bound)

lemma giant_cost (hd : Lin v (fun i => (d i).T)) :
    ExpLin v (fun i => (d i).giant.val) :=
  (places hd).mem (p := fun i => .finite (d i).giant)
    (fun i => (finite_mem_opens _).mpr (d i).giant_mem)

lemma haven_control (hd : Lin v (fun i => (d i).T)) :
    Cove.Control v (fun i => (d i).haven B) where
  places := places hd
  labels := Horizon.paddle_control (H := fun x : Σ _ : I, Job => (d x.1).toHorizon)
    B.width (hd.comp Sigma.fst) (fun x => x.2)

lemma cove_control (hd : Lin v (fun i => (d i).T)) :
    Cove.Control v (fun i => (d i).cove B) :=
  (haven_control B hd).narrow (fun i => (d i).span_le B)

lemma design_control (hd : Lin v (fun i => (d i).T)) :
    Design.Control v (fun i => (d i).design) where
  window := (Horizon.endpoint_control.comp (fun i => (d i).toHorizon)).mono hd
  gap := (ExpLin.const v 1).of_le' fun i => by
    have h : 1 ≤ ((d i).P.window 0).mass - b₀ := by
      linarith [(d i).endpoint_mass_ge,b₀_large]
    rw [abs_inv]
    exact inv_le_one_of_one_le₀ (h.trans (le_abs_self _))

lemma fleet_control (hd : Lin v (fun i => (d i).T)) :
    Fleet.Control v (fun i => (d i).fleet B) :=
  ⟨design_control hd,cove_control B hd⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort.Port
