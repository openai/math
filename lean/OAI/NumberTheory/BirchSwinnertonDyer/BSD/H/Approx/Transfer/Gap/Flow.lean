module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Approx.Transfer.Gap.Cut
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Approx.Transfer.Separation

/-!
# Local pricing tools for replicated box operations
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Approx.Transfer.Gap

open _root_.Filter Filter MeasureTheory Topology Packet P2 Model
open scoped RealInnerProductSpace NumberField
open scoped Classical

variable {F : Level}
open Reel
variable (g : Gap F) {I : Type} [Fintype I] {c : ℝ}

abbrev Desk (u : Submean F) := Reel DeskIx (CPlus u.place.p)

/-- A single letter film at the desk is a box operation. -/
def Film (v : FPlace F) (c : ℝ) (R : Reel DeskIx (CPlus v.p) g.Symbol) : Prop :=
  ∃ r : Reel Temp (CPlus v.p) g.Symbol,
    BoxOp (g.box v) g.decode r (c • g.A) (g.primary c) ∧
    R = reindex DeskZoom.t r

abbrev Row (I : Type) := I → g.Symbol

def word (p : g.Row I) (i : I) := g.decode (p i)

variable {g} {u : Submean F} {R : Desk u g.Symbol}
  {Λ : Type} [Finite Λ] [Nonempty Λ] {X : Desk u Λ}

namespace Film

variable (f : g.Film u.place c R)
include f

lemma stable : u.lens.Stable R := by
  obtain ⟨r,op,rfl⟩ := f
  intro B good
  have h := u.lens.stable_record ((c • g.A).place) good
  have k := op.safe (c := 0) (s := id) (v := c • g.A) h
    (by rw [zero_jog]; exact (DeskZoom.holds_record ..).mul_left _)
  have held := op.held_play u.lens.toZoom 0 id
  rw [zero_jog] at held
  have hk := k.1
  rw [mul_right_comm] at hk
  rw [← DeskZoom.play_id_zero]
  exact hk.congr (held.mul_left B).mul_record

lemma pin (I : Type) [Fintype I] (deep : g.Deep u.place) :
    u.lens.pin (reps I R) =
      Fintype.card I * (g.box u.place).diff g.M 0 (g.primary c) := by
  rw [(stable f).pin_reps I]
  obtain ⟨r,op,rfl⟩ := f
  have k := ((BoxOp.record_zero op.injective).mul op).price_alone
    u.lens 0 deep g.dec_cube g.size
  rw [map_mul,Zoom.play_record_zero,Zoom.play_id_zero] at k
  have zero := (g.box u.place).area_linear g.M 0
  rw [Stain.linear_zero] at zero
  rw [BoxShape.diff_eq _ _ .zero op.fit, zero,sub_zero,Lens.pin,mul_comm _ (Reel.record _ _)]
  exact congrArg (_ * ·) k

lemma held (I : Type) [Fintype I] :
    DeskZoom.Holds (reps I R) (fun _ => (c • g.A).place) id := by
  obtain ⟨r,op,rfl⟩ := f
  have h := op.held_play DeskZoom 0 id
  rw [zero_jog,Zoom.play_id_zero] at h
  have parts (i : I) := (h.pull (fun p : g.Row I => p i)).dvd
    (Finset.dvd_prod_of_mem (fun j => pull (fun p : g.Row I => p j) _) (Finset.mem_univ i))
  filter_upwards [eventually_all.mpr parts] with n hn
  exact fun _ _ eq => funext fun i => hn i eq

lemma safe (z : Λ → g.Row I) {a : Base} (good : u.lens.Good X)
    (hx : DeskZoom.Holds X (fun _ => a.place) z) :
    u.lens.Good (X * pull z (reps I R)) ∧
      u.lens.press X ≤ u.lens.press (X * pull z (reps I R)) := by
  obtain ⟨r,op,rfl⟩ := f
  simp only [reps_def,map_prod,pull_pull]
  apply ups good
  intro i B d k
  rw [← DeskZoom.play_zero]
  exact op.safe (v := a) k (by rw [zero_jog]; exact (hx.dvd d).comp (· i))

lemma range (deep : g.Deep u.place) (z : Λ → g.Row I) {w : Stain}
    (fit : w.Fit (g.box u.place).shell) (good : u.lens.Good X)
    (old : ∀ i, DeskZoom.Bounds X 0 (fun b => g.word (z b) i) (g.box u.place) w) :
    u.lens.Range X (pull z (reps I R)) 0
      (Fintype.card I * (g.box u.place).diff g.M w (g.primary c)) := by
  obtain ⟨r,op,rfl⟩ := f
  simp only [reps_def,map_prod,pull_pull]
  apply ranges good
  intro i B d k
  rw [← DeskZoom.play_zero]
  exact op.range k ((old i).dvd k.live d) fit deep (fun _ => g.dec_cube _)

lemma bounds (z : Λ → g.Row I) (good : u.lens.Good X)
    (d : pull z (reps I R) ∣ X) (i : I) :
    DeskZoom.Bounds X 0 (fun b => g.word (z b) i) (g.box u.place) (g.primary c) := by
  obtain ⟨r,op,rfl⟩ := f
  refine op.enforce (s := fun b => z b i) good.live ?_
  rw [DeskZoom.play_zero]
  simp only [reps_def,map_prod,pull_pull] at d
  have dvd := (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).trans d
  exact .of_forall fun _ => by obtain ⟨_,rfl⟩ := dvd; exact dvd_mul_right ..

end Film

lemma vector_fee {w : Stain} {m : ℕ}
    (good : u.lens.Good X)
    (z : Λ → I → 𝓞 g.D.K) (a : Base)
    (fit : w.Fit (g.box u.place).shell)
    (deep : (g.box u.place).Width m)
    (cube : ∀ i b, InCube g.basis m (z b i))
    (old : ∀ i, DeskZoom.Bounds X 0 (fun b => z b i) (g.box u.place) w) :
    u.lens.Range X (recAt a z) 0
      (Fintype.card I * (g.box u.place).diff m w (.linear a)) := by
  rw [recAt_pi]
  apply ranges good
  intro i B d k
  have fee := k.record_bound ((old i).dvd k.live d) fit deep (cube i) a
  rw [zero_jog] at fee
  exact fee

variable (g) in
omit [Fintype I] in
lemma word_injective : Function.Injective (g.word (I := I)) := by
  intro p p' e
  funext i
  simpa [word,decode] using congrArg (stamp g.D.K g.M) (congrFun e i)

/-- The ready packet anchored at the long location, with dilation. -/
def packet (g : Gap F) (Y : g.Pad I) (u : Submean F) (c : ℝ) : Desk u Y.Label :=
  shift (fun _ => c • g.A) (Y.reel u.place)

variable (Y : g.Pad I)

omit [Fintype I] in
lemma good_packet (u : Submean F) (c) : u.lens.Good (packet g Y u c) := by
  rw [packet,Lens.good_shift]
  exact Y.good u

omit [Fintype I] in
lemma held_packet (u : Submean F) (c) :
    DeskZoom.Holds (packet g Y u c) (fun _ => (c • g.A).place) Y.sym := by
  have h := (Y.held u.place).shift (c := 0) (fun _ => c • g.A)
  rw [zero_add] at h
  exact h

variable {Y}

/-- Forward-copy fee given the tap-copy, versus full forward-copy cost. -/
lemma Loaded.tap_inc (hy : g.Loaded Y) (deep : g.Deep u.place) (hc : 0 ≤ c) :
    c*(2*g.L * Y.entropy g.e.val + Fintype.card I * (g.rent - 2*g.L*g.bar)) ≤
    u.lens.inc (packet g Y u c) (recAt (c • g.tap) Y.sym) := by
  have good := good_packet Y u c
  have held := held_packet Y u c
  have gt := (record_cost good held (c • g.tap)).good
  have fee := vector_fee gt Y.sym (c • g.T) (g.copyOld_fit _ hc) deep.wide hy.small
    (fun i => (hy.cut gt.live (f := id) (a := c • g.A)
      (by rw [pull_id]; exact dvd_mul_right ..) i).copyOld hc
      (((DeskZoom.holds_record (fun _ => (c • g.tap).place) Y.sym).mul_left (packet g Y u c)).comp (· i)))
  have hi := fee.hi
  have lo := (record_cost
    (record_cost good held (c • g.T)).good (held.mul (recAt (c • g.T) Y.sym)) (c • g.tap)).lo
  have forth :
      u.lens.inc (packet g Y u c) (recAt (c • g.T) Y.sym) =
        (c * (2*g.L)) * Y.entropy g.e.val := by
    have eq : c • g.T = (c * (2*g.L)) • g.e.val + c • g.A := by
      rw [T,smul_add,smul_smul,add_comm]
    rw [eq, ← shift_recAt, packet,Lens.inc,← map_mul,Lens.press_shift,Lens.press_shift]
    exact (hy.ready.range_copy u (t := c*(2*g.L)) (mul_nonneg hc (by linarith only [g.L_pos]))).eq
  unfold Lens.inc at hi lo forth ⊢
  rw [mul_right_comm] at lo
  linarith only [hi,lo,forth, mul_le_mul_of_nonneg_left (g.copy_fee u.place hc)
    (Nat.cast_nonneg (Fintype.card I))]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Approx.Transfer.Gap
