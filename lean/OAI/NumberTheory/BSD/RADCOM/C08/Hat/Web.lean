module
public import OAI.NumberTheory.BSD.RADCOM.C08.Hat.Generic
public import OAI.NumberTheory.BSD.RADCOM.C08.Hat.Balance
public import OAI.NumberTheory.BSD.RADCOM.ST.Services
import OAI.NumberTheory.BSD.RADCOM.C08.Profile.Mass
import OAI.NumberTheory.BSD.RADCOM.C08.Renew.Slice
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Cross
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Product
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Reg
import OAI.NumberTheory.BSD.RADCOM.C08.Core.ActionBundle

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.PhaseRF.HatBase
open Sheet Arr OAI.NumberTheory.HeckeWeil.AR Coh Renew Filter Topology

set_option linter.unusedSectionVars false

variable [EvalTheory] [ST.UpgradeService]
  [KernelTheory] [PrSlotTheory] [InputThm] [C08.CoreTheory] [C08.SectionTheory]
  {W : Coh} [W.Here] [W.Scaled] [W.TorComplete]
  {S : GoodSet} {G : QGroup}
  {R : Rotation (W.evalBase S) G} [R.rotor.Law] [R.rotor.HasTapes]
  {F : PhaseRF W S G} (h : F.HatBase R) {B : Box} {P : Profile G}
  (m : F.Mark B P) {A : W.C.Ob} {X : W.G.Cut} (c : R.rotor.action.Code A X)
include h m

local notation "Φ" => R.rotor.action
local notation "Dₚ" => F.PS B P
local notation "U" => F.hat R B P

@[expose] def track (F : PhaseRF W S G) (P : Profile G) : Track G := ⟨F.Test, P, F.fam.ρ⟩

/-- Kernel for L inside the profile slot. -/
@[expose] def endpoint (F : PhaseRF W S G) (B : Box) (P) (w) (L) :=
  (W.η.arr (F.prExit B P w)).map (F.slotKer B w L)

local notation "T" => track F P
local notation "K" => endpoint F B P

variable {L M : Profile G}

theorem track_valid : (T).Valid where
  layer := h.st.layerable
  pos := h.ρ_pos
  zero := ⟨h.k.test_zero, bot_le⟩
  top := ⟨m.toTest, le_rfl⟩

omit m in
theorem endpoint_box (B w) : endpoint F B B.profile w = F.slotKer B w := by
  funext L
  rwₒ [endpoint, h.ps.exit_box, W.η.arr_id, Ob.map_id]
  exact inf_of_le_left (h.k.host_slotKer ..).le

theorem endpoint_le (w L) : K w L ≤ (W.η.ob (Dₚ w)).full := by
  have o := F.prExit_on B P w
  unfold endpoint
  wt

theorem reg_endpoint (w) (l : (T).Node L) : W.Reg (Dₚ w) (K w L) :=
  ((show F.Test L from l.test).regular.reg B w).map (h.ps.bundle m.regular B w) (F.prExit_on ..)

theorem len_endpoint (w) (l : L ≤ P) :
    len (K w L) = F.fam.ρ * (P.mass - L.mass) := by
  have o := F.prExit_on B P w
  have e := (h.k.host_slotKer B w L).le
  rwₒ [endpoint, len_map, h.ps.eta_exit_ker m.regular, gap_of_ge (h.k.slotKer_anti _ _ l),
    h.k.len_slotKer, h.k.len_slotKer, inf_eq_left.mpr (l.trans m.le), inf_eq_left.mpr m.le,
    show F.intensity = _ from h.haar, Intensity.m_haar, Intensity.m_haar]
  ring

theorem endpoint_zero (w) : K w 0 = (W.η.ob (Dₚ w)).full := by
  refine eq_of_len_eq (h.endpoint_le m w 0) ?_
  rw [h.len_endpoint m w (show 0 ≤ P from bot_le), Profile.mass_zero, sub_zero,
    ← h.rank_PS m w]; rfl

theorem endpoint_top (w) : K w P = ⊥ := by
  rw [endpoint, ← h.ps.eta_exit_ker m.regular, map_ker]

theorem size_endpoint (w) (s : (T).Span L M) :
    len (K w L) - len (K w M) = (T).size L M := by
  rw [h.len_endpoint m w s.lo.le, h.len_endpoint m w s.hi.le,
    Track.size, Profile.mass_sub s.le]
  dsimp [track]
  ring

theorem eval_endpoint (w) (l : L ≤ P) :
    (W.η.arr (F.prEval B P w)).comap (K w L) = F.ker w L := by
  have o := F.prExit_on B P w
  have ov := h.rf.valid.eval B w
  have e := (h.k.host_slotKer B w L).le
  rwₒ [endpoint, prEval, W.η.arr_compT, comap_comp, Arr.comap_map,
    h.ps.eta_exit_ker m.regular, inf_of_le_left, sup_of_le_right (h.k.slotKer_anti _ _ l),
    h.k.ker_of_le_box (l.trans m.le)]

theorem rad_endpoint {p : Nat.Primes} (hp : p ∈ S) {u v : ℝ} (l : u ≤ v) (L) :
    (W.η.arr ((F.prSlot B P).rad p u v)).comap (K v L) = K u L := by
  have s := h.ps.flow m.regular B
  have vs := s.valid
  have vb := h.rf.valid.slot B
  have e := h.ps.exit m.regular B
  have q : (W.η.arr ((F.prSlot B P).rad p u v)).map (K u L) = K v L := by
    rwₒ [endpoint, endpoint, ← map_comp, ← W.η.arr_compT, ← e.rad, W.η.arr_compT,
      map_comp, h.k.map_slotKer_rad _ hp l]
  have b := h.endpoint_le m u L
  rwₒ [← q, (s.isogeny hp l).generic.mono.comap_map]

/- Exact transport of leakage when endpoints pull back. -/
omit h m in
private theorem gap_push {C D : W.C.Ob} {f} (o : f :ₒ C ⟶ D)
    {l n Y} (hl : l ≤ (W.η.ob D).full) (hn : n ≤ (W.η.ob D).full)
    (hy : Y ≤ (W.η.ob A).full)
    {l' n'} (el : (W.η.arr f).comap l = l') (en : (W.η.arr f).comap n = n')
    {x y} (ex : (W.η.arr (f * A.id)).map x = y) :
    gap (atCut (W.η.ob A) y l) (W.cyl D A n Y) =
      gap (atCut (W.η.ob A) x l') (W.cyl C A n' Y) := by
  have z := W.η.arr_on o
  subst y l' n'
  rwₒ [Renew.atCut, W.η.arr_mul, W.η.arr_id, ← map_inf_comap,
    gap_map _ (inf_le_of_right_le (comap_le_full ..)), comap_mul_id,
    Coh.cyl, ← z.tgt, comap_mul_id_cross, z.src]
  rfl

local notation "Y" => R.rotor.action.tr A X
include c

private theorem leak_of_gamma (l : L ≤ P) (n : M ≤ P) (z : Z G) (r : ℝ)
    (b : ∀ v, gap ((F.kernel v).masked R.rotor A X L)
            (W.cyl (F.fam.T v) A (F.ker v M) (Y z)) ≤ r) (u) :
    gap (atCut (W.η.ob A) (U u A X) (K u L))
      (W.cyl (Dₚ u) A (K u M) (Y z)) ≤ r := by
  have s := h.gather m c
  have y := (c.tr z).le
  unfold Renew.atCut
  apply le_of_tendsto (((s.tendsto u).inf_nhds tendsto_const_nhds).gap tendsto_const_nhds)
  filter_upwards [eventually_ge_atTop u] with v uv
  have g := (h.ps.flow m.regular B).valid
  have e := h.ps.eval m.regular B
  rw [show gap (_ ⊓ _) _ = gap (atCut (W.η.ob A) _ (K u L)) _ from rfl,
    ← gap_push (g.rad _ u v) (h.endpoint_le m v L) (h.endpoint_le m v M)
      y (h.rad_endpoint m s.hp uv L) (h.rad_endpoint m s.hp uv M) (s.map_grab uv),
    gap_push (e.on v) (h.endpoint_le m v L) (h.endpoint_le m v M)
      y (h.eval_endpoint m v l) (h.eval_endpoint m v n)
      (x := F.Γ R v A X) (y := F.evaluated R B P v A X) rfl]
  exact b v

theorem web (w) :
    Web T (W.η.ob (Dₚ w)) (W.η.ob A) (U w A X) (K w) (len X) Y := by
  have anti : Antitone (K w) :=
    fun _ _ l => Arr.map_mono _ (h.k.slotKer_anti B w l)
  exact {
    toValid := h.track_valid m
    host := fun _ => h.endpoint_le m w _
    anti := fun s => anti s.le
    gap_le := fun s => by rw [gap_of_ge (anti s.le), h.size_endpoint m w s]
    Y_le := fun z => (c.tr z).le
    Y_len := c.core.len_tr
    high := h.endpoint_zero m w
    low := h.endpoint_top m w
    le := h.hat_le m c w
    leak := by
      intro ε e
      obtain ⟨δ,d,l⟩ := c.core.uniform_masked e
      refine ⟨δ,d,?_⟩
      intro L M z t
      apply h.leak_of_gamma m c t.lo.le t.hi.le
      intro v
      have b := l (h.input v) L t.thin
      rw [add_tsub_cancel_of_le t.le, mul_comm _ ε] at b
      exact b }

omit m in
/-- Uniform leakage also for thin profiles which needn't be tests,
in arbitrary slots (needed for the stable-rank argument). -/
theorem leak_box (ε : ℝ) (he : 0 < ε) :
    ∃ δ > 0, ∀ {B : Box} {L : Profile G} {z}, L ≤ B.profile → L.ThinAt z δ → ∀ w,
      gap (F.boxHat R B w A X) (W.cyl (F.fam.S B w) A (F.slotKer B w L) (Y z)) ≤
        ε * (F.fam.ρ * L.mass) := by
  obtain ⟨δ,d,l⟩ := c.core.uniform_masked he
  refine ⟨δ,d,?_⟩
  intro B L z lp t w
  have m := h.mark_box B
  have b := h.leak_of_gamma m c (L := 0) bot_le lp z (ε * (F.fam.ρ * L.mass)) (fun v => by
    have b := l (h.input v) 0 t
    rw [zero_add, mul_comm _ ε] at b
    exact b) w
  rw [h.endpoint_zero m, at_full (h.hat_le m c w), h.endpoint_box, h.ps.PS_box] at b
  exact b

theorem inf_hat {V} (d : (Φ).Code A V) (w) :
    U w A (X ⊓ V) = U w A X ⊓ U w A V := by
  have i := c.inf d
  refine eq_of_len (le_inf (h.mono_hat m i c inf_le_left w)
    (h.mono_hat m i d inf_le_right w)) ?_
  rw [h.len_hat m i]
  exact ((h.web m c w).inf (h.web m d w)
    (fun z => by rw [← c.core.tr_inf d.core, i.core.len_tr])).len_le

theorem sup_hat {V} (d : (Φ).Code A V) (w) :
    U w A (X ⊔ V) = U w A X ⊔ U w A V := by
  have s := c.sup d
  refine (eq_of_len_eq (sup_le (h.mono_hat m c s le_sup_left w)
    (h.mono_hat m d s le_sup_right w)) ?_).symm
  have l := len_val (U w A X) (U w A V)
  rw [← h.inf_hat m c d, h.len_hat m c, h.len_hat m d, h.len_hat m (c.inf d)] at l
  rw [h.len_hat m s]
  linear_combination l - W.r (Dₚ w) * (len_val X V)

theorem gap_hat {V} (d : (Φ).Code A V) (w) :
    gap (U w A X) (U w A V) = W.r (Dₚ w) * gap X V := by
  rw [gap_eq, gap_eq, ← h.inf_hat m c d, h.len_hat m c, h.len_hat m (c.inf d), mul_sub]

theorem dist_hat {V} (d : (Φ).Code A V) (w) :
    dist (U w A X) (U w A V) = W.r (Dₚ w) * dist X V := by
  rw [Cut.dist_eq, Cut.dist_eq, d1, d1, h.gap_hat m c d, h.gap_hat m d c, mul_add]

theorem map_hat {D f} (d : W.Neutral D) (i : W.Integral A D f) (w) :
    U w D (f.map X) = ((W.η.ob (Dₚ w)).id * f).map (U w A X) := by
  have p := c.map i d
  refine (eq_of_len_eq (h.map_hat_le m c p i le_rfl w) ?_).symm
  have k := i.clear_ker c.neutral d
  have o := i.on
  have b := h.hat_le m c w
  have x := c.le
  rwₒ [h.len_hat m p, len_map, len_map, ker_id_mul, ← h.clear_hat m k,
    h.gap_hat m c (k.code Φ)]

end OAI.NumberTheory.BSD.RADCOM.PhaseRF.HatBase
