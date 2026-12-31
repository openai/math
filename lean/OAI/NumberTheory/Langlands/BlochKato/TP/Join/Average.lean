module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Join.Cached
public import OAI.NumberTheory.Langlands.BlochKato.TP.Join.Due
import OAI.NumberTheory.Langlands.BlochKato.TP.Join.Mix
import OAI.NumberTheory.Langlands.BlochKato.TP.Join.Probe.BillPacking

/-!
# Averaging marker placements

Produce a sound raw family with the wire, marker twist, and swap tests in the limit.
No pencil translations are needed yet: swap cost for each fixed band is controlled by
packing many placements into the total band.
-/

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Join
noncomputable section

open Twist Script Filter Finset

section

variable {I : Type} {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, Measured (C i)]
  (U : UFrame I) {A : Anch} {μ : Type}

/-- Marker twist tests eventual in raw grids. -/
public structure Crop (q : ∀ i, Raw (C i) (Context A μ)) where
  box : ∀ i, Base μ × Tw μ → Sb (q i).Y
  empty (p : Base μ) : ∀ᶠ i in U.f, box i (p,0) = (q i).w p.full
  bound (p t) : ∀ᶠ i in U.f, box i (p,t) ≤ (q i).w (Base.full (p + cost t))
  anchor (p : Base μ) (t a) : ∀ᶠ i in U.f,
    rk (box i (p,t) ⊓ (q i).w (Base.attach (p + cost t) a)) = vol (p.attach a)
  obey {s t : Term μ} : Req s t → ∀ᶠ i in U.f, s.eval (box i) ≤ t.eval (box i)

end

variable {μ : Type}

section
variable {C : Ac.{0}} [Abel C] [Measured C] [Tensor C] {X : C}

private theorem Mix.term {ι : Type} {s : Finset ι} {r} (m : Mix X s r)
    (b : ι → Base μ × Tw μ → Sb X) (t : Term μ) :
    t.eval (fun x => m.sub (fun i => b i x)) =
      m.sub (fun i => t.eval (b i)) := by
  induction t with
  | box => rfl
  | bot => exact m.bot.symm
  | sup _ _ h k => simp only [Term.eval]; rw [h,k,m.sup]
  | inf _ _ h k => simp only [Term.eval]; rw [h,k,m.inf]

private theorem Mix.base_rank [Fintype μ] [DecidableEq μ] {N : ℕ} (hn : 0 < N)
    (m : Mix X (univ : Finset (Placement μ N)) (divisor μ N))
    (x : Placement μ N → Sb X) (r : ℝ)
    (h : ∀ j, rk (x j) = (bandVol (total μ N))⁻¹ * r) :
    rk (m.sub x) = r := by
  simp only [m.rank,h,sum_const,card_univ,nsmul_eq_mul]
  rw [mul_comm _ (divisor _ _), ← mul_assoc, divisor_card hn,
      ← bandVol_total, mul_inv_cancel_left₀ (bandVol_total_pos μ hn).ne']

end

variable {I : Type} {U : UFrame I} {A : Anch}
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, Measured (C i)] [∀ i, Tensor (C i)]
  {z : ∀ i, Raw (C i) (WPin A)}
  {N : I → ℕ}

section
variable [Fintype μ] [DecidableEq μ]
  (m : ∀ i, Mix (z i).Y (univ : Finset (Placement μ (N i))) (divisor μ (N i)))
  (D : ∀ i, Context A μ → Sb (z i).Y)
  {T : ∀ i, Placement μ (N i) → Base μ × Tw μ → Sb (z i).Y}

@[instance_reducible] private def crops (i : I) : Raw (C i) (Context A μ) where
  Y := (m i).obj
  w c := (m i).sub (fun k => D i (here k c))

variable {D} (e : StageOK U.f N μ A (fun _ => rk) (fun i => (z i).w) D T)

private def package (hn : ∀ i, 0 < N i) : Crop U (crops m D) where
  box i x := (m i).sub (fun k => T i k x)
  empty p := (e.empty p).mono fun _ h => congrArg _ (funext h)
  bound p t := (e.cost_le p t).mono fun i h => (m i).sub_mono h
  anchor p t a := by
    filter_upwards [e.anchor p t a] with i h
    simp only [crops]
    rw [← (m i).inf]
    exact Mix.base_rank (hn i) (m i) _ _ h
  obey h := by
    filter_upwards [e.obey h] with i hi
    rw [(m i).term, (m i).term]
    exact (m i).sub_mono hi

include e in
private theorem sound (hn : ∀ i, 0 < N i) (wide : Tendsto N U.f atTop) :
    Raw.Sound U vol (crops m D) := by
  constructor
  · rintro ⟨p,b⟩ ⟨q,c⟩
    filter_upwards [e.inf p q, wide.eventually (eventually_inside b),
        wide.eventually (eventually_inside c)] with i ei hb hc
    simp only [crops]
    rw [← (m i).inf]
    refine congrArg _ (funext fun k => ?_)
    change D i (p ⊓ q, locate _ k (b ⊓ c)) = _
    rw [locate_inf]
    exact ei _ _ (hb _) (hc _)
  · intro c
    apply tendsto_const_nhds.congr'
    filter_upwards [e.rank_eq c.1, wide.eventually (eventually_inside c.2)] with i ei hc
    refine (Mix.base_rank (hn i) (m i) (fun k => D i (here k c)) _ fun k => ?_).symm
    rw [← vol_here k c]
    exact ei _ (hc _)

variable [∀ i, TensorMeasured (C i)]
  {H : Type} [Fintype H]
  {Y : ∀ i, C i} (x : ∀ i, Node H → Sb (Y i))
  (p : Node H → WPin A)

include e in
private theorem tiled (root : ∀ j, ∀ᶠ i in U.f, x i j ≤ x i .root)
    (le : ∀ j, p j ≤ p .root) :
    ∀ᶠ i in U.f, Tiled (N i) (fun b => due (x i) (fun j => D i (p j,b))) := by
  filter_upwards [eventually_all.mpr root,
    eventually_all.mpr fun j => e.inf (p j) (p .root),
    eventually_all.mpr fun j => e.inf (p j) (p j),
    eventually_all.mpr fun j => e.rank_eq (p j)]
    with i hi hle hinf hrk
  refine Probe.tiled (fun b => toProbe (x i) (fun j => D i (p j,b))) ?_ ?_
    (fun j k => rk (x i j) * ((bandVol (total μ (N i)))⁻¹ * max (wWidth (p k)) 0)) ?_
    (Sb.rk_bot _)
  · intro b hb j k
    have hk : D i (p k,b) ≤ D i (p .root,b) :=
      inf_eq_left.mp (by rw [← hle k b b hb hb, inf_eq_left.mpr (le k), inf_idem])
    exact inf_eq_left.mp (by
      simp only [toProbe]
      rw [← tensor_inf, inf_eq_left.mpr (hi j), inf_eq_left.mpr hk])
  · intro b c hb hc j k
    simp only [toProbe]
    rw [← tensor_inf, inf_idem, ← hinf k b c hb hc, inf_idem]
  · intro b hb j k
    simp [toProbe, rk_tensor,hrk k b hb,vol,padding,mul_assoc,bandVol_prod]

include e in
private theorem bound_crop (hn : ∀ i, 0 < N i) (wide : Tendsto N U.f atTop)
    (root : ∀ j, ∀ᶠ i in U.f, x i j ≤ x i .root)
    (le : ∀ j, p j ≤ p .root) (s : ℝ)
    (test : ∀ᶠ i in U.f, due (x i) (fun j => (z i).w (p j)) ≤ s)
    (b : Band μ) :
    ∃ f : I → ℝ, Tendsto f U.f (nhds (s * bandVol b)) ∧ ∀ᶠ i in U.f,
      due (x i) (fun j => (crops m D i).w (p j,b)) ≤ f i := by
  refine ⟨fun i => s * mold (N i) b, ?_, ?_⟩
  · rw [bandVol_prod]
    exact ((mold_limit b).comp wide).const_mul s
  filter_upwards [tiled e x p root le, wide.eventually (eventually_inside b),
    test, eventually_all.mpr fun j => e.all_eq (p j)] with i hi fit test all
  simp only [crops]
  rw [(m i).fee]
  apply (hi.pack (hn i) b fit).trans
  exact mul_le_mul_of_nonneg_right (by simpa only [all] using test) (mold_nonneg ..)

end

variable {P : Type} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
  {b : Piers P} {k : Beacon P A}
  {y : ∀ i, Raw (C i) P}

public theorem average [Finite μ]
    [∀ i, TensorMeasured (C i)] (all : ∀ i, AllLengths (C i))
    (w : Working U.f b y k μ N z)
    (snd : Raw.Sound U b.size y)
    (v : k.Valid b) :
    ∃ q : ∀ i, Raw (C i) (Context A μ), Raw.Sound U vol q ∧ Nonempty (Crop U q) ∧
      ∀ (n : k.I) (g : Pin), 0 < Pin.width g →
        ∀ B : Band μ, ∃ f : I → ℝ,
          Tendsto f U.f (nhds (k.fee n g * bandVol B)) ∧
          ∀ᶠ i in U.f,
            due (fun j => (y i).w (k.pole b n g j))
                (fun j => (q i).w (k.shore n g j,B)) ≤ f i := by
  classical
  cases nonempty_fintype μ
  obtain ⟨D,T,e⟩ := w.stage
  let m (i) := Classical.choice
    (mix_exists_length (z i).Y (univ : Finset (Placement μ (N i))) (divisor_pos μ (w.pos i)).le)
  refine ⟨crops m D, sound m e w.pos w.wide, ⟨package m e w.pos⟩, fun n g hg B => ?_⟩
  exact bound_crop m e (fun i j => (y i).w (k.pole b n g j)) (k.shore n g)
    w.pos w.wide (fun _ => snd.mono (v.pole_le ..)) (k.shore_le n g) _ (w.test n g hg) B

end
end OAI.NumberTheory.Langlands.BlochKato.TP.Join
