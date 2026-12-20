module
public import OAI.NumberTheory.BSD.RADCOM.C07.A.Single.DBTransfer
public import OAI.NumberTheory.BSD.RADCOM.C07.A.Loom.Bed

/-!
# Diagonal bound on a vertical and horizontal thread

We assume it generically at each box. We transfer it by restriction
to all subboxes of a given root, then specialize to any stage.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open Sheet Cones Arr Ob Single OAI.NumberTheory.HeckeWeil.AR

variable {W : Coh} [W.Here] {Ps : GoodSet} {Λ : Type*} {a c : ℝ}
  {z : Weft (CombStage.gen : CombStage W Ps) Λ}

local notation "gen" => (CombStage.gen : CombStage W Ps)

namespace Cones

def Weft.spec (z : Weft (CombStage.gen : CombStage W Ps) Λ)
    (s : CombStage W Ps) : Weft s Λ :=
  ⟨z.obj,fun g x => s.sp z.obj (z.pkt g x)⟩

variable [W.TorComplete]

namespace Warp.Good

theorem pull_spec {v : Warp W Λ} (h : v.Good Ps a) (s : CombStage W Ps)
    (hz : z.Good c) (hz' : (z.spec s).Good c) :
    (v.frame z).Pull (v.frame (z.spec s)) v.B v.B (gen).q s.q
      (v.mass gen z.obj) (v.mass s z.obj) a c (s.sp (v.obj * z.obj)) s.d := by
  have m := s.monoScale (h.bundle.mul hz.bundle)
  exact {
    src := h.regular hz
    tgt := h.regular hz'
    root := le_rfl
    mult := by simp [LoomBed.mass, CombStage.d]
    nonneg := s.d_nonneg
    mapsTo := fun _ hx => m.mem hx
    mono := m.mono
    coscale := m.coscale
    box_le A _ := (s.sp_right (h.host A) hz.bundle).ge
    y_le g x := (s.sp_right (h.host_vert g x) hz.bundle).ge
    z_le g x := (s.sp_left h.bundle ⟨hz.bundle,(hz.fan.mem g x).2⟩).ge
  }

theorem pull_of_epi {v v' : Warp W Λ} (h : v.Good Ps a) (h' : v'.Good Ps a)
    (root : v.B ≤ v'.B) (mult : v.ρ = v'.ρ) {s : CombStage W Ps}
    {z : Weft s Λ} (hz : z.Good c)
    {f : s.S.Arr} (t : f :ₒ s.F.ob v'.obj ⟶ s.F.ob v.obj) (e : f.Epi)
    (box : ∀ ⦃A⦄, A ≤ v.B → f.map ((v'.grid s).box A) ≤ (v.grid s).box A)
    (y : ∀ g x, f.map (v'.pkt s g x) ≤ v.pkt s g x) :
    (v.frame z).Pull (v'.frame z) v.B v'.B s.q s.q
      (v.mass s z.obj) (v'.mass s z.obj) a c (f * (s.F.ob z.obj).id).comap 1 := by
  let g := f * (s.F.ob z.obj).id
  have tg : g :ₒ s.F.ob (v'.obj * z.obj) ⟶ s.F.ob (v.obj * z.obj) := by
    rw [s.ob_mul, s.ob_mul]
    exact t.mul ⟨rfl,rfl⟩
  have ee : g.Epi := e.mul_of_rectangle (epi_id _)
  have le {x x' p} (hx : x' ≤ s.hi v'.obj) (hp : p ≤ s.hi z.obj) (m : f.map x' ≤ x) :
      x' * p ≤ g.comap (x * p) := by
    unfold g
    rw [← map_le_iff_le_comap, map_mul_cut (t.src.symm ▸ hx) hp, map_id]
    · exact mul_le_mul' m inf_le_left
    · rw [src_mul,t.src,src_id,full_mul]
      exact mul_le_mul' hx hp
  refine {
    src := h.regular hz
    tgt := h'.regular hz
    root := root
    mult := by rw [one_mul]; unfold LoomBed.mass; rw [mult]
    nonneg := zero_le_one
    mapsTo := ?_
    mono := fun _ _ _ _ h => g.comap_mono h
    coscale := ?_
    box_le A ha := le (h'.box_le s A) le_rfl (box ha)
    y_le i x := le ((h'.fan s).mem i x).2 le_rfl (y i x)
    z_le i x := le le_rfl (hz.fan.mem i x).2 (by rw [map_full t.src,e.im,t.tgt])
  }
  · intro x _
    refine ⟨bot_le, ?_⟩
    change g.comap x ≤ (s.F.ob (v'.obj * z.obj)).full
    simpa only [tg.src] using g.comap_le_full x
  · intro x hx
    change s.q (s.hi (v'.obj * z.obj)) - s.q (g.comap x) = _
    rw [CombStage.q_comap _ tg.src, ee.im, tg.tgt,
      sup_eq_right.mpr (show x ≤ s.hi _ from hx.2), one_mul]
    rfl

end Warp.Good
end Cones

namespace Sheet.Table

variable [W.TorComplete] [Infinite Λ] {R : W.C.RF}
  {σ : Box → ℝ → Λ → ℝ → W.G.Cut}

theorem Threaded.db (h : R.Threaded Ps a σ) (s : CombStage W Ps)
    (hz : z.Good c) (hz' : (z.spec s).Good c)
    (B : Box) (w : ℝ) (diag : ∀ A, ((R.warp σ A w).frame z).Diag A (gen).q a c) :
    let v := R.warp σ B w
    (v.frame (z.spec s)).DB B s.q (v.mass s z.obj) a c := by
  apply ((h.good B w).pull_spec s hz hz').db
  intro A ha
  change A ≤ B at ha
  have dba := ((h.good A w).regular hz).dbAt rfl (gen).q.zero (diag A)
  let t := (gen).F.arr_on (h.rf.valid.res B A w)
  refine ((h.good A w).pull_of_epi (h.good B w) ha rfl hz t
    (h.rf.stage_epi_res gen w ha) ?_ (h.map_res B A w)).dbAt le_rfl dba
  intro D hd
  change ((gen).F.arr _).map (((R.loomBed B w).grid gen).box D) ≤ _
  rw [← h.rf.loomBed_comap_box gen w ha hd, map_comap]
  exact inf_le_right

end Sheet.Table
end OAI.NumberTheory.BSD.RADCOM
