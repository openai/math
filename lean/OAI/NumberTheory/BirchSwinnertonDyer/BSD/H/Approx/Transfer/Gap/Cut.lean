module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Approx.Transfer.Gap.GapFee
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.PacketBase
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.BoxPrice

/-!
# Spectral conditions for box transfer

A packet inserted in a live context achieves the packet depth bounds
(`Cut`). From these and holdings we read the profiles needed to charge the
flows at intermediate pressures.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Approx.Transfer.Gap

open _root_.Filter Filter MeasureTheory Topology Packet P2 Model
open scoped RealInnerProductSpace NumberField
open scoped Classical

variable {F : Level}

variable (g : Gap F) {v : FPlace F}
variable {Λ : Type} [Finite Λ] [Nonempty Λ] {R : Reel DeskIx (CPlus v.p) Λ}

/-- Which stains the packet supplies at an anchor `a`. -/
def Paid (a : Base) (x : Stain) : Prop :=
  ∀ q ∈ g.wedge, x.h q ≤ pitch a q ∧ (q ∉ g.band → x.j q ≤ pitch a q)

structure Cut (v : FPlace F) (R : Reel DeskIx (CPlus v.p) Λ) (a : Base) (y : Λ → 𝓞 g.D.K) : Prop where
  held : DeskZoom.Holds R (fun _ => a.place) y
  bounds {x} (paid : g.Paid a x) : DeskZoom.Bounds R 0 y (g.box v) x

lemma cut_live {a : Base} {y : Λ → 𝓞 g.D.K} (h : g.Cut v R a y) : DeskZoom.Live R :=
  (h.bounds (x := .linear a) (fun _ _ => ⟨le_rfl,fun _ => le_rfl⟩)).live

lemma left_neg : g.left < 0 :=
  div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith [g.ε_pos]) g.L_pos) g.d_pos

lemma right_pos : 0 < g.right :=
  div_pos (mul_pos (by linarith [g.ε_pos]) g.L_pos) g.d_pos

private lemma escape {q : Plane} (nw : q ∉ g.wedge) (ne : horizontal g.e q ≠ 0) :
    ∃ d ∈ g.slab.dirs, 0 < pitch d q := by
  by_contra! h
  refine nw ⟨?_,h⟩
  have l := h _ (Sector.mem_dirs_slab.mpr (Or.inl rfl))
  have r := h _ (Sector.mem_dirs_slab.mpr (Or.inr rfl))
  simp only [pitch_sub,pitch_smul,pitch_axis] at l r
  by_contra! hn
  change horizontal g.e q ≤ 0 at hn
  linarith [mul_lt_mul_of_neg_right (g.left_neg.trans g.right_pos) (lt_of_le_of_ne hn ne)]

abbrev basis : Packet.Basis g.D.K := NumberField.RingOfIntegers.basis g.D.K
abbrev Pad (I : Type) := Stock F (I → 𝓞 g.D.K)
abbrev Symbol := Model.Letter g.D.K g.M
abbrev decode := readLetter g.D.K g.M

variable {I : Type}

/-- Our choice of packet. -/
structure Loaded (Y : g.Pad I) : Prop extends Fits g.basis g.D.τ g.req Y where
  also : ∀ d ∈ g.slab.dirs, Y.Also d

variable {g} {Y : g.Pad I}

-- As in `Stock.sector_ready`, the stock itself reads off all these bounds.
lemma Loaded.port (hy : g.Loaded Y) (v : FPlace F) (i : I) :
    g.Cut v (Y.reel v) 0 (fun b => Y.sym b i) := by
  refine ⟨(Y.held v).comp (· i), ?_⟩
  intro x h
  apply Zoom.Bounds.of_center (c := 0) (Y.live v) ((Y.held v).comp (· i))
  suffices (g.box v).Reads ((Y.mic v).readK (· i)) 0 x by
    simpa [Stock.mic,Zoom.mic_readK] using this
  filter_upwards [(g.box v).shell.ae_region] with q reg
  by_cases w : q ∈ g.wedge
  · obtain ⟨h₁,h₂⟩ := h q w
    refine ⟨.nonpos (sub_nonpos.mpr h₁), ?_⟩
    by_cases b : q ∈ g.band
    · exact (hy.tagged i).gTint b v _ _
    · exact .nonpos (sub_nonpos.mpr (h₂ b))
  · obtain ⟨d,hd,p⟩ := g.escape w (abs_pos.mp ((g.box v).shell.pos.trans reg.1))
    obtain ⟨δ,hδ,lt⟩ := exists_between p
    let U : Cell := .cut (-Base.plane d) (-δ)
    have m (q) : q ∈ U ↔ δ < pitch d q := by
      rw [Cell.mem_cut (neg_ne_zero.mpr hδ.ne'),inner_neg_left,neg_lt_neg_iff]; rfl
    exact .vanished ((m q).mpr lt)
      (((hy.also d hd).page _).zero_readK hδ (fun r h => ((m r).mp h).le) _)

lemma Loaded.cut (hy : g.Loaded Y) (live : DeskZoom.Live R)
    {a : Base} {f : Λ → Y.Label}
    (dvd : Reel.pull f (Reel.shift (fun _ => a) (Y.reel v)) ∣ R)
    (i : I) :
    g.Cut v R a (fun b => Y.sym (f b) i) := by
  let d : DeskIx → Base := fun _ => a
  have port := hy.port v i
  have dv : Reel.attach d f (Y.reel v) ∣ R := by
    rwa [Reel.attach_def, ← Reel.pull_shift]
  refine ⟨?_, ?_⟩
  · have holds : DeskZoom.Holds (Y.reel v) (locs 0) (fun b => Y.sym b i) := port.held
    have j := (holds.attach d f).dvd dv
    rw [zero_add] at j
    exact j
  · intro x h
    have paid : g.Paid 0 (x.shift (-a)) := by
      intro q w
      obtain ⟨h₁,h₂⟩ := h q w
      simpa [← sub_eq_add_neg,sub_nonpos] using And.intro h₁ h₂
    have j := (port.bounds paid).attach (d := d) (f := f) live (.of_forall fun i => by
      obtain ⟨_,rfl⟩ := dv; exact dvd_mul_right ..)
    rw [zero_add, show d = jog 0 a from (zero_jog a).symm] at j
    simpa using j.shift

variable {x y : Λ → 𝓞 g.D.K} {c : ℝ}

omit [Finite Λ] [Nonempty Λ] in
lemma jog0 {d : Base} {z : Λ → 𝓞 g.D.K} (h : DeskZoom.Holds R (fun _ => d.place) z) :
    DeskZoom.Holds R (locs (jog 0 d)) z := by rw [zero_jog]; exact h

lemma Cut.back (hc : 0 ≤ c)
    (hy : g.Cut v R (c • g.A) y)
    (hx : DeskZoom.Holds R (fun _ => (c • g.A).place) x)
    (ht : DeskZoom.Holds R (fun _ => (c • g.tap).place) (x+y)) :
    DeskZoom.Bounds R 0 x (g.box v) (g.back c) := by
  have paid : g.Paid (c • g.A) (g.back c) := by
    intro q _
    exact ⟨by simp [Gap.back], fun h => by simp [Gap.back,h]⟩
  rw [← add_sub_cancel_right x y]
  have ha : DeskZoom.Holds R (fun _ => (c • g.A).place) (x+y) := hx.zip_call hy.held (·+·)
  have b := hy.bounds paid
  refine Zoom.Bounds.sub ?_ b (jog0 ha) (jog0 hy.held)
  apply ((Zoom.Bounds.linear b.live (jog0 ha)).join (.linear b.live (jog0 ht))).mono
  · exact .of_forall fun q => le_max_of_le_left (pitch_smul ..).symm.le
  · refine .of_forall fun q => ?_
    by_cases h : q ∈ g.band
    · simp [Gap.back,h,mul_max_of_nonneg _ _ hc]
    · simp [Gap.back,h]

lemma Cut.before
    (hy : g.Cut v R g.A y)
    (hx : DeskZoom.Holds R (fun _ => g.A.place) x)
    (bx : DeskZoom.Bounds R 0 x (g.box v) (g.primary g.κ)) :
    DeskZoom.Bounds R 0 (x+y) (g.box v) g.before := by
  have paid : g.Paid g.A g.before := by
    intro q w
    exact ⟨by simp [Gap.before,w], fun b => by simp [Gap.before,w,b]⟩
  refine Zoom.Bounds.add ?_ (hy.bounds paid) (jog0 hx) (jog0 hy.held)
  apply ((Zoom.Bounds.linear bx.live (jog0 hx)).join bx).mono
  · refine .of_forall fun q => ?_
    by_cases w : q ∈ g.wedge
    · simp [Gap.before,w]
    · simpa [Gap.before,w,primary] using g.off_wedge w
  · refine .of_forall fun q => ?_
    by_cases w : q ∈ g.wedge
    · by_cases b : q ∈ g.band <;> simp [Gap.before,primary,w,b]
    · simpa [Gap.before,w,primary] using (g.off_wedge w).trans (max_le_max le_rfl
        (mul_le_mul_of_nonneg_left (g.A_J q) g.κ_pos.le))

lemma Cut.copyOld (hc : 0 ≤ c)
    (hy : g.Cut v R (c • g.A) y)
    (ht : DeskZoom.Holds R (fun _ => (c • g.tap).place) y) :
    DeskZoom.Bounds R 0 y (g.box v) (g.copyOld c) := by
  let z : Stain :=
    ⟨g.wedge.piecewise (pitch (c • g.A)) ((g.copyOld c).h),
     (g.wedge \ g.band).piecewise (pitch (c • g.A)) ((g.copyOld c).j)⟩
  have paid : g.Paid (c • g.A) z := by
    intro q w
    exact ⟨by simp [z,w], fun b => by
      simp only [z]
      rw [Set.piecewise_eq_of_mem _ _ _ (show q ∈ g.wedge \ g.band from ⟨w,b⟩)]⟩
  have b := hy.bounds paid
  apply (b.join (.linear b.live (jog0 ht))).mono
  · refine .of_forall fun q => ?_
    by_cases w : q ∈ g.wedge
    · simp [z,Gap.copyOld,w,mul_max_of_nonneg _ _ hc]
    · simp [z,w]
  · refine .of_forall fun q => ?_
    simp only [z,Stain.join_j]
    by_cases w : q ∈ g.wedge \ g.band
    · rw [Set.piecewise_eq_of_mem _ _ _ w]
      simp [Gap.copyOld,w.1,w.2,mul_max_of_nonneg _ _ hc]
    · rw [Set.piecewise_eq_of_notMem _ _ _ w]
      exact le_max_left _ _

variable (g)

lemma size : Real.log (Nat.card g.Symbol) = Module.finrank ℚ g.D.K * Real.log g.M := by
  rw [Nat.card_eq_fintype_card]
  simp only [Symbol,Letter,Fintype.card_fun,ZMod.card,card_idx,Nat.cast_pow,Real.log_pow]

lemma dec_cube (a : g.Symbol) : InCube g.basis g.M (g.decode a) := by
  intro i
  change coef g.D.K (readLetter g.D.K g.M a) i ∈ _
  rw [coef_readLetter]
  exact ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr (ZMod.val_lt _)⟩

/-- Local width adequate. -/
abbrev Deep (v : FPlace F) := (g.box v).Width g.M

variable {g}

lemma Deep.wide (hw : g.Deep v) : (g.box v).Width (2*g.M) :=
  ⟨by have := hw.pos; omega, dvd_mul_of_dvd_right hw.dvd _⟩

lemma Loaded.small (hy : g.Loaded Y) (i : I) (a : Y.Label) :
    InCube g.basis (2*g.M) (Y.sym a i) :=
  InCube.mono (n := g.M) (hy.cube _ (Y.sym_mem a) i) (by omega)

lemma Loaded.plus (hy : g.Loaded Y) (i : I) (a : Y.Label) (b : g.Symbol) :
    InCube g.basis (2*g.M) (g.decode b + Y.sym a i) := by
  intro j
  rw [map_add,Finsupp.add_apply, two_mul,Nat.cast_add]
  have h := g.dec_cube b j
  have k := hy.cube _ (Y.sym_mem a) i j
  exact ⟨add_nonneg h.1 k.1, add_lt_add h.2 k.2⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Approx.Transfer.Gap
