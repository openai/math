module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.Concert
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.StageAccess
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Gauss.API
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Approx.Warm
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Approx.Site
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Geometry

/-!
# Warmth via scalar comparison
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Approx

open Row Flat P2 _root_.Filter Filter Topology
open P2.Count (Scale)
open scoped NumberField ENNReal Classical

structure Prism (F : Type) [Field F] [NumberField F] [Places F]
    (D : Type) [Fintype D] extends AdelicAtlas (supply F).toSampling D where
  same (v t i) (a : Ten Base (CPlus v.p)) :
    loc v t i (a.push (Space.ofBase D)) =
      (supply F).loc v t i (a.push (Space.ofBase _))

namespace Prism

variable {F D : Type} [Field F] [NumberField F] [Places F] [Fintype D]
  {v : FPlace F} (g : Prism F D)

theorem exists_prism : Nonempty (Prism F D) := by
  obtain ⟨a,-,h⟩ := (supply F).extensions D
  exact ⟨⟨a,h⟩⟩

def scalar : Gauss.SVal D := Gauss.axisVal east g.geo

theorem geom : Gauss.Geometric g.scalar :=
  Gauss.axisVal_geometric _ _ g.geo_realizes g.geo_triv g.geo_homogeneous

variable (σ : Scale) (z : Site v) {d : ℝ}

/-- Work at mode separation d; placement coordinates in these units. -/
def filterTF (d : ℝ) (i : Draw v) : TF (Space Base D) (CPlus v.p) :=
  let L := U σ i.toShot
  (((g.loc v i.t i.ω).pull (Space.dilate L)).pull (Space.dilate d)).scale L⁻¹
    (inv_pos.mpr (U_pos ..))

def tune (hd : 0 < d) : Stereo (z.siteMap σ).hub (Space Base D) where
  inc x := Space.ofBase D (d⁻¹ • x)
  p i := g.filterTF σ d i.1
  compat i a := by
    change _ = (z.siteMap σ).base i.1 a
    simp only [filterTF,TF.scale_apply,TF.pull_apply,Setup.base,Ten.push_push,Space.dilate_ofBase,
      smul_inv_smul₀ hd.ne']
    let b := a.push (fun x => U σ i.1.toShot • x)
    have k := congrArg (wbScale (U σ i.1.toShot)⁻¹) (g.same v i.1.t i.1.ω b)
    simp only [b,Ten.push_push] at k
    exact k

theorem tuned_real (hd : 0 < d) (a : Ten (Space Base D) F) (h : ∀ w, a.BasicAt w) :
    Tendsto (fun i => ((g.tune σ z hd).p i).real (a.mapCoeff (CPlus.embed v)))
      (z.siteMap σ).hub.u (𝓝 (d * g.geo.real a)) := by
  have k := z.tensor g.toAdelicAtlas σ (a.push (Space.dilate d)) h
  rw [g.geo_homogeneous hd] at k
  simp only [tune,filterTF,TF.scale_real,TF.pull_real]
  simp only [div_eq_inv_mul] at k
  exact k.comp (z.siteMap σ).outer

theorem tuned_weight (hd : 0 < d) (a : Ten (Space Base D) F) (h : ∀ w, a.BasicAt w) :
    weight (z.siteMap σ).hub.u d 0
      (fun i => (g.tune σ z hd).p i (a.mapCoeff (CPlus.embed v))) =
        ENNReal.ofReal (wbExp (g.geo a)) := by
  have nz : (a.mapCoeff (CPlus.embed v)).NZ ↔ a.NZ := by
    rw [Ten.nz_iff,Ten.nz_iff]
    exact exists_congr fun i => show CPlus.embed v (a.val i) ≠ 0 ↔ _ by simp
  by_cases ha : a.NZ
  · simp only [weight,Pi.zero_apply,neg_zero,WithBot.coe_zero,add_zero,
      ← TF.coe_real _ ha, ← TF.coe_real _ (nz.mpr ha), fire_coe,wbExp_coe]
    have k := ENNReal.tendsto_ofReal ((g.tuned_real σ z hd a h).div_const d).rexp
    rw [mul_div_cancel_left₀ _ hd.ne'] at k
    exact k.limUnder_eq
  · simp [(TF.eq_bot_iff _ _).mpr ha,(TF.eq_bot_iff _ _).mpr (mt nz.mp ha), weight_bot]

variable {I : Type} [Fintype I] (S : Gauss.Format (Gauss.Point D) I) (hd : 0 < d)

def frame := S.asH.map (Gauss.axisPlace east)

theorem tuned_int (x : I → ℤ) :
    weight (z.siteMap σ).hub.u d 0
      (fun i => ((g.tune σ z hd).p i).on (frame S) (fun y => ↑(x y))) =
      ENNReal.ofReal (g.scalar S fun y => ↑(x y)) := by
  rw [scalar, Gauss.axisVal_eq]
  simp only [Rat.cast_intCast]
  let a : Ten (Space Base D) F := .of (frame S) (fun y => ↑(x y))
  have map : a.mapCoeff (CPlus.embed v) = Ten.of (frame S) (fun y => ↑(x y)) := by
    exact congrArg (Ten.of (frame S)) (funext fun y => map_intCast (CPlus.embed v) (x y))
  have h := g.tuned_weight σ z hd a (fun w y => by
    change ‖algebraMap F w.Completion (↑(x y))‖ ≤ 1
    rw [← CPlus.norm_embed]
    simpa using norm_coeff w (↑(x y)))
  rw [map] at h
  exact h

def tip (D : Type) := Space.ofBase D east.val

abbrev dial : Pulse (z.siteMap σ).hub := ⟨Row.rev east, d, hd⟩

@[simp] theorem inc_remote :
    (g.tune σ z hd).inc (dial σ z hd).remote = tip D :=
  by
    simp [tune,tip,Pulse.remote,pos,inv_smul_smul₀ hd.ne']

@[simp] theorem inc_zero : (g.tune σ z hd).inc 0 = 0 := by simp [tune]

def forecast {α β : Type} [Fintype α] [Fintype β]
    (s : I → Matrix α β ℤ) :=
  g.scalar (S.prod (Gauss.ends β α)) (fun y => ↑(Stereo.board s y))

theorem live {α β : Type} [Fintype α] [Fintype β] (s : I → Matrix α β ℤ) :
    (g.tune σ z hd).play (dial σ z hd) (frame S) (fun i => cloth (s i)) = ENNReal.ofReal (g.forecast S s) := by
  have h := g.tuned_int σ z (S.prod (Gauss.ends β α)) hd (Stereo.board s)
  rw [Stereo.live_cloth,inc_zero,inc_remote]
  rw [frame,Gauss.ends,Gauss.Format.asH_prod,Gauss.Format.asH_prod,Gauss.Format.asH_leg,
    Gauss.Format.asH_leg,Format.map_prod,Format.map_prod,Format.map_leg,Format.map_leg,
    Gauss.axisPlace_e,Gauss.axisPlace_zero] at h
  exact h

theorem box (f : I → ℤ) :
    (g.tune σ z hd).play (dial σ z hd) (frame S) (fun i => cloth (Pulse.box f i)) =
      ENNReal.ofReal (g.scalar S fun i => ↑(f i)) := by
  rw [live,forecast]
  congr 1
  exact g.geom.toScalar.reindex_of_eq
    { toFun := Prod.fst
      invFun := fun i => (i,(),()) }
    (and_iff_left (by exact ⟨fun _ => rfl,fun _ => rfl⟩)) (fun _ => rfl)

def universal (F : Type) [Field F] [NumberField F] [Places F] : Set H2.Law :=
  {L | ∀ (v : FPlace F) σ (z : Site v) m, ((z.siteMap σ).venue m).raw.Obeys L}

theorem tag_eq (T : Finset (Gauss.Point D)) :
    tagWidth g.scalar T = g.geo.width (T.image (Gauss.axisPlace east)) := by
  rw [← TF.pull_width,tagWidth,scalar,Gauss.axisVal_eq,Gauss.Format.asH_pi]
  let t := Ten.diag F T Bool
  rw [show (fun x : T → Bool => ((if ∃ i, x = fun _ => i then 1 else 0 : ℚ) : F)) = t.val by
    funext x; dsimp only [t]; rw [Ten.diag_val]; split <;> simp]
  let p := g.geo.pull (Gauss.axisPlace east)
  change Real.log (wbExp (p t)) / Real.log 2 = p.width T
  rw [← p.coe_real (Ten.diag_nz _ _),wbExp_coe,Real.log_exp]
  rfl

theorem width_limit (T : Finset (Space Base D)) :
    Tendsto (fun i => ((g.tune σ z hd).p i).width T) (z.siteMap σ).hub.u
      (𝓝 (d * g.geo.width T)) := by
  have h := g.tuned_real σ z hd (Ten.diag F T Bool) (fun w x => by
    rw [Ten.diag_val]
    split <;> simp)
  rw [Ten.mapCoeff_diag (CPlus.embed v)] at h
  simp only [TF.width,← mul_div_assoc]
  exact h.div_const _

theorem heats : Heats g.scalar (universal F) := by
  intro T h0 h1
  let U := T.image (Gauss.axisPlace east)
  have hx : 0 ∈ U := Finset.mem_image.mpr ⟨_,h0,Gauss.axisPlace_zero _⟩
  have hy : tip D ∈ U := Finset.mem_image.mpr ⟨_,h1,Gauss.axisPlace_e _⟩
  rw [g.tag_eq]
  have hw : 1 ≤ g.geo.width U := by
    refine le_trans ?_ (g.geo.dist_le_width hx hy)
    rw [g.geo_realizes]
    change 1 ≤ dist (Space.ofBase D 0) (Space.ofBase D east.val)
    rw [Space.isometry_ofBase.dist_eq,dist_zero_left,east.property]
  refine ⟨hw,?_⟩
  intro E hs ht hf M hM v σ z m
  have hl : 0 < E.price g.scalar := g.geom.toScalar.pos _ (by simpa [funext_iff] using ht)
  have hk : 0 < E.budget g.scalar := g.geom.toScalar.pos _ (by simpa [funext_iff] using hs)
  let s i := Matrix.of fun a b => E.s (i,b,a)
  refine Venue.concert E.t s (fun _ _ _ => rfl) (w:=g.geo.width U) hl hk ?_ hM rfl rfl
  intro d hd
  refine ⟨_,g.tune σ z hd,frame E.F,?_,g.box σ z E.F hd E.t,g.live σ z E.F hd s⟩
  refine Stereo.control _ (dial σ z hd) _ (zero_lt_one.trans_le hw) U
    ((E.F.asH_on.mpr hf).map (fun _ k => Finset.mem_image_of_mem _ k))
    (by rwa [inc_zero]) (by rwa [inc_remote]) (g.width_limit σ z hd U)

private theorem small_const {I J R K : Type} [CommRing R] [NormedField K]
    (s : SiteMap I R J K) {x : K} (hx : x ≠ 0) :
    s.hub.Small (fun _ => x) := by
  have k := tendsto_const_nhds (x:=Real.log ‖x‖) |>.div_atTop s.scale
  have l := Cheap.of_zero (k.comp s.outer)
  exact l.mono (fun i => le_of_eq (s.temp_base _ _ hx))

theorem warm : Warm (universal F) where
  division n hn v σ z m := by
    have h : (n : CPlus v.p) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    let a : (z.siteMap σ).Sample → CPlus v.p := fun _ => (↑n : CPlus v.p)⁻¹
    exact Venue.division (L:=divisionLaw n) (0 : Fin 1) n a
      (small_const _ (inv_ne_zero h))
      (funext fun _ => by simp [a,h]) (by simp [divisionLaw]) rfl rfl
  choice D _ _ := by
    obtain ⟨g⟩ := exists_prism (F:=F) (D:=D)
    refine ⟨g.scalar,g.geom,?_,g.heats⟩
    rw [scalar, Gauss.axisVal_reversed _ _ g.geo_invariant]
    exact g.geom

theorem result (F : Type) [Field F] [NumberField F] [Places F] :
    Warm {L | ∀ (v : FPlace F) σ (z : Site v) m, (z.atlas σ m).geo.Obeys L} := by
  refine (warm (F:=F)).mono fun L h v σ z m => ?_
  rw [Site.atlas,stage_eq]
  exact H2.Raw.obeys_completion _ (h v σ z m)

end Prism
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Approx
