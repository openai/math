module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Accessor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SensorAtlas.Masks
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SensorAtlas.Window
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.InfBasic

/-!
## Assembly of the laws: a realization from the model

The realization from any Pareto-extreme symmetric law on a full joint wire is a world.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory
open scoped ENNReal

namespace BSD.P2
open SharedCat Probe Stone Privacy

namespace SensorAtlas
namespace Marked

variable (A : Marked) (N : A.Model)

theorem free_image {T : Set ℝ} {U : Set A.Block} (hU : A.star ⁻¹' U ⊆ T)
    {p} (hp : (A.realization N).Free T p) :
    ∃ s, Free U s ∧ N.alg s = p := by
  induction hp with
  | rect D h => exact ⟨_, A.free_rect U D (fun i hi => h i (hU hi)), rfl⟩
  | jet D i h hi =>
    exact ⟨_, A.free_jet U D (fun j hj => h j (hU hj)) i (fun k => hi (hU k)) .., rfl⟩
  | inf _ _ ih₁ ih₂ =>
    obtain ⟨s,hs,rfl⟩ := ih₁
    obtain ⟨t,ht,rfl⟩ := ih₂
    exact ⟨_,hs.inf ht,N.inf s t⟩

section

variable {T : Set ℝ} {M : Type} [AddCommGroup M] [Finite M]

/-- Restrict the hull's laws to rectangles and jets. -/
theorem extend {R : A.Reservation} (hR : A.star ⁻¹' R.T ⊆ T)
    (D : N.up.Seed M R.region) :
    (A.realization N).Extension T D.base D.hull where
  inf_base := by
    rw [realization_base]
    exact (tight D R.region.ref_mem).trans D.fiber_ref
  scale hp _ w := by
    obtain ⟨s,hs,rfl⟩ := A.free_image N hR hp
    rw [w.unique (N.width s)]
    change esize (D.hull ⊓ N.up.W M s) = _
    rw [tight D hs]
    exact D.esize_fiber hs
  mono := D.mono_push
  project_inf hp hp' := by
    obtain ⟨s,hs,rfl⟩ := A.free_image N hR hp
    obtain ⟨t,ht,rfl⟩ := A.free_image N hR hp'
    exact projects D hs ht

open Colors

/-- Invariance under ordinary permutations fixing a countable set of blocks. -/
theorem supported (H : Subobject (N.q.W M)) (hle : H ≤ N.W M A.O) :
    ∃ U : Set A.Block, U.Countable ∧
      ∀ γ, Respects γ U → N.sub M (A.C.ordinary γ) H = H := by
  have hfin := ne_top_of_le_ne_top (N.finite_W _ _) (esize_mono hle)
  obtain ⟨d,hd,h⟩ := N.support_sub H hfin
  obtain ⟨U,hU,k⟩ := support_blocks d hd
  refine ⟨U,hU,fun γ hγ => Eq.symm (eq_of_le_of_esize_le
    (h _ (k _ (ordinary_allowed.mpr hγ) (ordinary_O γ).ge)) ?_ hfin)⟩
  rw [N.esize_sub]
  change ENNReal.ofReal (A.v (act _ A.O)) * _ ≤ _
  rw [ordinary_O,v_O,ENNReal.ofReal_one,one_mul]

theorem extend_axially (hT : T.Countable)
    (H : Subobject (N.q.up.W M)) (hle : H ≤ N.up.W M A.O)
    (hinv : (A.realization N).AxiallyOver T H) :
    ∃ E, (A.realization N).Extension T H E := by
  obtain ⟨U,hU,k⟩ := A.supported N.up H hle
  -- Reserve T on the distinguished color; other colors as in U.
  let R : A.Reservation := ⟨_, room_countable <| (hT.image A.star).union
    (hU.mono (Set.inter_subset_left (t := {b | b.1 ≠ none})))⟩
  have hR : A.star ⁻¹' R.T ⊆ T := by
    rintro i (⟨j,hj,h⟩|⟨_,hn⟩)
    · exact A.star.injective h ▸ hj
    · exact (hn rfl).elim
  have fixed : ∀ g ∈ R.region.ordinary, N.up.sub M g H = H := by
    rintro _ ⟨γ, (hγ : Respects γ R.T), rfl⟩
    let f : A.C.Γ := fun c => c.elim (γ none) (fun _ => 1)
    let g : A.C.Γ := fun c => c.elim 1 (fun _ => γ c)
    have e : γ = f * g := by
      funext c; cases c
      · exact (mul_one _).symm
      · exact (one_mul _).symm
    have hg : Respects g U := by
      rintro (_|c) x hx
      · rfl
      · exact hγ (.inr ⟨hx, fun h => by cases h⟩)
    rw [e,map_mul,N.up.sub_mul,k g hg]
    obtain ⟨σ,hs⟩ := A.direct.surjective f
    rw [← hs]
    refine hinv σ (fun c => Equiv.ext fun x => A.labels.injective ?_)
      (fun i hi => A.labels.injective ?_)
    · rw [← A.direct_label,hs]
      rfl
    · rw [← A.direct_label,hs]
      exact hγ (.inl ⟨i,hi,rfl⟩)
  exact ⟨_,A.extend N hR ⟨H,hle,fun hg => fixed _ hg⟩⟩

end

theorem axial : (A.realization N).AxialLaws where
  countable H hle := by
    rw [realization_base] at hle
    obtain ⟨U,hU,k⟩ := A.supported N.up H hle
    refine ⟨_, hU.image (fun b => A.labels.symm b.2), fun γ axial hg => k (A.direct γ) ?_⟩
    intro c x hx
    obtain ⟨i,rfl⟩ := A.labels.surjective x
    rw [A.direct_label]
    apply congrArg
    cases c with
    | none => exact hg i ⟨_,hx,A.labels.symm_apply_apply _⟩
    | some c => exact DFunLike.congr_fun (axial c) i
  extend hT _ _ _ H hle hinv := by
    rw [realization_base] at hle
    exact A.extend_axially N hT H hle hinv

section Binary

local notation "K₂" => ZMod 2

def pin (i : ℝ) : Unit ↪ ℝ := ⟨fun _ => i,fun _ _ _ => rfl⟩

theorem pin_depth (i : ℝ) (v : Test) {t : ℝ} (ht : 0 < t) :
    (A.window (pin i) A.onePole).alg N (A.step v t) =
      (A.realization N).rect (Box.single i (A.ref - t • v.pole)) := by
  have e := (A.link N).depth (pin i) (fun _ => (A.realization N).ref) ()
    v.pos t
  rw [posPart_eq_self.mpr ht.le,Box.window_base] at e
  exact e

theorem pin_row (i : ℝ) (v : Test) {t : ℝ} (ht : 0 < t) :
    (A.window (pin i) A.onePole).row N K₂ (A.step v t) =
      ((A.realization N).rect (Box.single i (A.ref - t • v.pole))).group N.q K₂ := by
  rw [← A.pin_depth N i v ht]
  rfl

variable {N} (D : N.Seed K₂ A.all.region)

theorem pin_band (i : ℝ) :
    (A.window (pin i) A.onePole).band D ⊤ = D.base := by
  rw [Frame.band,← A.rect_window,Box.window_base,A.rect_base]
  exact D.fiber_ref

@[expose] public section

/-- Strict mask stability along a test pole, on a distinguished axis.
Like `Realization.MaskStable`, but on the given model itself, e.g.
the base site or its saturation, and allowing any unit-width positive
pole (cf. `Test.cell`). -/
def Stable (i : ℝ) (v : Test) : Prop :=
  let F (t : ℝ) := (A.realization N).rect (Box.single i (A.ref - t • v.pole))
  ∀ ⦃t s : ℝ⦄, 0 < t → t < s → s < A.b →
    ∀ ⦃U⦄ (x y : N.B.L U K₂), (F s).read x → D.base.part (N.q.cls y) →
      (D.base ⊔ (F t).group N.q K₂).part (N.q.cls (x * y))

end

theorem masked {i v} (h : A.Stable D i v) :
    Masked D (A.win (pin i)) v := by
  intro t s ht hs hb
  change Products
    ((A.window (pin i) A.onePole).row N K₂ (A.step v s))
    ((A.window (pin i) A.onePole).band D ⊤)
    (D.hull ⊔ (A.window (pin i) A.onePole).row N K₂ (A.step v t))
  rw [A.pin_row N i v ht,A.pin_row N i v (ht.trans hs),pin_band]
  have hb' : D.base ≤ D.hull := D.fiber_ref.ge.trans (D.le_hull A.all.region.ref_mem)
  intro U x y hx hy
  exact Passes.mono (h ht hs hb x y
    ((Passes.group_iff ((A.realization N).q_le_rect _)).mp hx) hy)
    (sup_le_sup hb' le_rfl)

public theorem certificate {i : ℝ} {u v w : Test}
    (huv : u.Apart v) (huw : u.Apart w) (hvw : v.Apart w)
    (mu : A.Stable D i u) (mv : A.Stable D i v) (mw : A.Stable D i w) :
    ∃ L H, D.Certificate L H := by
  obtain ⟨hc,hm⟩ := mask_closure D huv huw hvw (A.masked D mu) (A.masked D mv) (A.masked D mw)
  exact D.certify free_all allowed_all (tight D) (projects D) hc hm

end Binary

variable {d} (hd : A.action.withBot.Best d)

theorem transport : (A.realization hd.model).Transport where
  extend hT _ _ _ H hle hinv := (A.axial hd.model).extend hT H hle fun g _ => hinv g
  visibility i H hle hinv _ _ _ huv huw hvw mu mv mw := by
    rw [realization_base] at hle
    let D : hd.model.up.Seed (ZMod 2) A.all.region := ⟨H, hle, by
      rintro _ ⟨γ,-,rfl⟩
      obtain ⟨σ,rfl⟩ := A.direct.surjective γ
      exact hinv σ (fun _ h => h.elim)⟩
    obtain ⟨_,_,c⟩ := A.certificate D (i := i) (Test.apart_place huv)
      (Test.apart_place huw) (Test.apart_place hvw) mu mv mw
    obtain ⟨p,h⟩ := hd.visible D c
    rw [realization_base]
    exact ⟨p,D.fraction,h⟩

open Colors in
theorem probeSupport : (A.realization hd.model).ProbeSupport := by
  intro U
  obtain ⟨D,hD,lift⟩ := hd.finite_support U
  obtain ⟨F,-,sensors⟩ := cover D hD A.empty
  refine ⟨_, F.X.finite_toSet.image (fun b => (b.1,A.labels.symm b.2)),
    fun f g h => lift (A.C.ordinary (A.direct f)) (A.C.ordinary (A.direct g)) ?_⟩
  have agree (i : A.Axis) (hi : i.1 ∈ F.X) :
      (A.C.ordinary (A.direct f)).val i = (A.C.ordinary (A.direct g)).val i := by
    rcases i with ⟨⟨c,x⟩,i⟩
    rw [ordinary_copy _ _ _ i,ordinary_copy _ _ _ i]
    congr 1
    congr 1
    exact congrArg A.labels (h _ _ ⟨_,hi,rfl⟩)
  obtain ⟨n,p⟩ := Sends.enlarge (m := F.plan)
    (ordinary_good (A.direct g)) (Finset.empty_subset _)
  have q : Sends (A.C.ordinary (A.direct f)) F.plan n :=
    .of_ordinary fun i => (agree _ (F.plan.hit i)).trans (p.follows i)
  intro s hs
  obtain ⟨x,hx,rfl⟩ := sensors s hs
  exact ((F.act_put q hx).trans (F.act_put p hx).symm).le

public theorem world (h : A.J.Full) : (A.realization hd.model).World :=
  (Realization.world_iff_heavy _).mpr
    ⟨⟨hd.toLaw.realDim, hd.toLaw.realDim.probe_loss⟩, A.transport hd,
      A.probeSupport hd, A.axial hd.model, A.maps_jet hd.model, _, _, h, rfl, ⟨A.link hd.model⟩⟩

end Marked
end SensorAtlas

end BSD.P2

end OAI.NumberTheory.BirchSwinnertonDyer
