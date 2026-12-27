module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC.Pencil
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Properties
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CurveDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LineEval
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CurveAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Recipe

/-! Geometry: degree and sections. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC

open BSD

open AlgebraicGeometry CategoryTheory Common

variable {S T : Type} [CommRing S] [CommRing T]


def Curve.model (X : SAC.Curve) : SchemeModel (@X.Pt) (@X.map) :=
  ⟨X.X, fun _ => Equiv.refl _, fun _ _ _ => rfl⟩

@[instance_reducible] def Curve.curve (X : SAC.Curve) : Common.Curve X.K :=
  ⟨⟨@X.Pt, @X.map, ⟨X.model⟩⟩, ⟨X.model,X.smooth,X.proper,X.geom⟩⟩

@[instance_reducible] def Curve.bar (X : SAC.Curve) : Common.Curve Qbar := X.curve.bc X.j

@[instance_reducible] def ProjectivePoint.pt (p : ProjectivePoint S) : PS.Point (Fin 2) S :=
  ⟨p.kernel,p.invertible⟩

namespace Pencil
variable (P : Pencil)

@[instance_reducible] def proj : P.curve.toSch ⟶ PS P.K (Fin 2) where
  app _ x := (P.pi x).pt
  naturality i h x := by
    symm
    change PS.Point.map _ _ = _
    rw [PS.Point.map_eq_iff]
    exact P.natural i h x

@[instance_reducible] def baseLine : LineBundle P.curve.toSch :=
  (PS.hyperplane _ _).pull P.proj

def coord (n : Fin 2) : P.baseLine.Section :=
  (PS.coord _ n).pull P.proj

@[instance_reducible] def line : LineBundle P.bar.toSch :=
  P.baseLine.bc P.j

def z (n : Fin 2) : P.line.Section :=
  (P.coord n).bc P.j

def total (f : P.K →+* S) : P.baseLine.Total f ≃ P.Frame f where
  toFun t := ⟨t.point,t.frame.coord⟩
  invFun u := ⟨u.x,.ofEquiv u.e.symm⟩
  left_inv := by
    rintro ⟨x,d⟩
    have : LineMod.Frame.ofEquiv d.coord.symm = d := by ext; simp [LineMod.Frame.ofEquiv]
    exact congrArg (LineBundle.TotalRaw.mk x) this
  right_inv := by
    rintro ⟨x,e⟩
    let d : (P.baseLine.fiber x).Frame := .ofEquiv e.symm
    have h : d.coord = e := by
      apply LinearEquiv.ext
      intro y
      symm
      rw [d.eq_coord_iff]
      change e y • e.symm 1 = y
      rw [← e.symm.map_smul,smul_eq_mul,mul_one,e.symm_apply_apply]
    exact congrArg (Frame.mk x) h

lemma total_coord (f : P.K →+* S) (u : P.baseLine.Total f) (k : Fin 2) :
    (P.total f u).coord k = u.coord (P.coord k) := rfl


def geo (f : Qbar →+* S) : P.line.Total f ≃ P.Frame (f.comp P.j) := P.total _

lemma generated : LineBundle.Generated P.coord := LineBundle.Generated.pull (PS.generated _ _) P.proj

lemma geo_coord (f : Qbar →+* S) (u : P.line.Total f) (k) :
    (P.geo f u).coord k = u.coord (P.z k) := rfl

lemma total_ext {f : P.K →+* S} (u v : P.baseLine.Total f)
    (hx : u.point = v.point)
    (h : ∀ k, u.coord (P.coord k) = v.coord (P.coord k)) :
    u = v := by
  rcases u with ⟨x,d⟩
  rcases v with ⟨y,e⟩
  change x = y at hx
  subst y
  have he : d.coord.toLinearMap = e.coord.toLinearMap := by
    apply LinearMap.ext_on (P.generated x)
    rintro _ ⟨k,rfl⟩
    exact h k
  refine congrArg _ (LineMod.Frame.ext (d.coord.injective ?_))
  rw [d.coord_val]
  exact (e.coord_val.symm).trans (DFunLike.congr_fun he.symm _)

/-! ## Degree -/

lemma generate (x : P.bar.pts Qbar) : (P.z 0).app x ≠ 0 ∨ (P.z 1).app x ≠ 0 := by
  have hz : LineBundle.Generated P.z := LineBundle.Generated.bc (@generated P) P.j
  obtain ⟨i,h⟩ := LineBundle.Generated.field hz x
  fin_cases i
  · exact Or.inl h
  · exact Or.inr h

lemma separates :
    ∃ (s : P.line.Section) (x y : P.bar.pts Qbar), s.app x = 0 ∧ s.app y ≠ 0 := by
  let s (v : Fin 2 →₀ Qbar) := v.sum (fun i a => a • P.z i)
  have hz (v) (x : P.bar.pts Qbar) : (s v).app x = 0 ↔ v ∈ (P.pi x).kernel := by
    have e : (s v).app x = (P.pi x).pt.proj v := by
      rw [PS.Point.proj_eq_sum]
      change P.line.evalSection x (s v) = _
      simp only [s,Finsupp.sum,map_sum,LinearMap.map_smulₛₗ]
      rfl
    rw [e]
    change v ∈ (P.pi x).pt.proj.ker ↔ _
    exact iff_of_eq (congrArg (v ∈ ·) (PS.Point.ker_proj (P.pi x).pt))
  by_contra! h
  obtain ⟨x,y,hxy⟩ := P.nonconstant
  apply hxy
  ext v
  rw [← hz, ← hz]
  exact ⟨h _ _ _, h _ _ _⟩


open LineBundle

lemma degree_pos : 0 < P.line.degree := by
  obtain ⟨s,x,y,hx,hy⟩ := P.separates
  have hs : s ≠ 0 := by rintro rfl; exact hy rfl
  rw [LineBundle.Section.degree_eq_zeroCount hs]
  have := LineBundle.Section.one_le_order_iff.mpr hx
  rw [s.order_eq_zeros hs] at this
  have h : 1 ≤ s.zeros x := by exact_mod_cast this
  have hm : x ∈ s.zeros.support := Finsupp.mem_support_iff.mpr (by omega)
  have : 0 < s.zeroCount := h.trans (Finset.single_le_sum (f := fun y => s.zeros y)
    (by intros; omega) hm)
  exact_mod_cast this

lemma z_ne : P.z 0 ≠ 0 := by
  obtain ⟨x,hx⟩ := (P.z 1).exists_zero P.degree_pos
  have := (P.generate x).resolve_right (not_not.mpr hx)
  intro h
  apply this
  rw [h]; rfl

open scoped PowerSeries ENat

lemma coord_order (x : P.Point) :
    (⨅ u, ⨅ (_ : P.center u = x), (u.coord 0).order) = (P.z 0).order x := by
  apply le_antisymm
  · refine le_iInf fun y => le_iInf fun h => le_iInf fun d => ?_
    exact iInf_le_of_le (P.geo PowerSeries.C ⟨y,d⟩) (iInf_le _ h)
  · refine le_iInf fun u => le_iInf fun h => ?_
    obtain ⟨⟨y,d⟩,rfl⟩ := (P.geo PowerSeries.C).surjective u
    exact (P.z 0).order_le y h d

lemma zeros_count : P.zeros = (P.z 0).zeroCount := by
  let v := (P.z 0).zeros
  simp_rw [zeros,P.coord_order,(P.z 0).order_eq_zeros P.z_ne,← Nat.cast_sum]
  change (⨆ s, ((∑ x ∈ s, v x : ℕ) : ℕ∞)) = _
  apply le_antisymm
  · refine iSup_le fun s => Nat.cast_le.mpr ?_
    classical
    refine (Finset.sum_le_sum_of_subset (Finset.subset_union_left (s₂ := v.support))).trans ?_
    exact (Finset.sum_subset Finset.subset_union_right
      (fun _ _ h => Finsupp.notMem_support_iff.mp h)).ge
  · exact le_iSup (fun s => ((∑ x ∈ s, v x : ℕ) : ℕ∞)) v.support

lemma zeros_deg : P.zeros = P.deg := by rw [deg,P.zeros_count,_root_.ENat.toNat_natCast]

lemma deg_eq : (P.deg : ℤ) = P.line.degree := by
  rw [deg,P.zeros_count,_root_.ENat.toNat_natCast,LineBundle.Section.degree_eq_zeroCount P.z_ne]

lemma deg_pos : 0 < P.deg := by
  have h := P.degree_pos
  rw [← P.deg_eq] at h
  exact_mod_cast h


/-! ## Frames -/

lemma map_scaled {f : P.K →+* S} {g : P.K →+* T}
    (i : S →+* T) (h : i.comp f = g)
    (u : P.Frame f) (v : P.Frame g) (hx : P.map i h u.x = v.x) (a : Tˣ)
    (ha : ∀ k, v.coord k = a * i (u.coord k)) :
    (P.total g).symm v = a⁻¹ • P.baseLine.mapTotal i h ((P.total f).symm u) := by
  obtain ⟨u,rfl⟩ := (P.total f).surjective u
  obtain ⟨v,rfl⟩ := (P.total g).surjective v
  simp only [Equiv.symm_apply_apply]
  refine P.total_ext _ _ hx.symm (fun k => ?_)
  rw [Total.smul_coord,mapTotal_coord,inv_inv]
  exact ha k

lemma frameOver {f : P.K →+* S} {g : P.K →+* T}
    (i : S →+* T) (h : i.comp f = g) (u : P.Frame f) :
    ∃ v : P.Frame g, P.map i h u.x = v.x ∧ ∀ k, v.coord k = i (u.coord k) := by
  obtain ⟨u,rfl⟩ := (P.total f).surjective u
  exact ⟨P.total g (P.baseLine.mapTotal i h u), rfl,
    fun k => P.baseLine.mapTotal_coord u i h (P.coord k)⟩

/-! ## Sections -/

variable {d : ℕ}

def read (s : (P.line ^ d).Section) : P.Section d where
  val f u := ((P.geo f).symm u).read s
  homogeneous := by
    intro S T _ _ f g i hi h u v hx a ha
    have e : i.comp f = g := RingHom.ext (fun x => hi x trivial)
    have m : (P.geo g).symm v = a⁻¹ • P.line.mapTotal i e ((P.geo f).symm u) :=
      P.map_scaled i h u v hx a ha
    dsimp only
    rw [m,Total.smul_read,Total.map_read,inv_inv]

lemma read_over (s : (P.baseLine ^ d).Section) :
    P.Homogeneous d (Set.range P.j) (P.read (s.bc P.j)).val := by
  intro S T _ _ f g i _ h u v hx a ha
  change ((P.total _).symm v).read s = _ * i (((P.total _).symm u).read s)
  rw [P.map_scaled i h u v hx a ha,Total.smul_read,Total.map_read,inv_inv]


lemma read_geo (s : (P.line ^ d).Section) (f : Qbar →+* S) (u : P.line.Total f) :
    (P.read s).val f (P.geo f u) = u.read s := by
  change ((P.geo f).symm _).read s = _
  rw [Equiv.symm_apply_apply]

private lemma descend_total {R : Type} [CommRing R] {X : Sch R} (L : LineBundle X)
    (v : ∀ {S : Type} [CommRing S] (f : R →+* S), L.Total f → S)
    (nat : ∀ {S T : Type} [CommRing S] [CommRing T] (f : R →+* S) (g : R →+* T)
      (i : S →+* T) (h : i.comp f = g) (a : L.Total f),
      v g (L.mapTotal i h a) = i (v f a))
    (hom : ∀ {S : Type} [CommRing S] (f : R →+* S)
      (a : L.Total f) (c : Sˣ), v f (c • a) = ↑(c⁻¹) ^ d * v f a) :
    ∃ s : (L ^ d).Section, ∀ {S : Type} [CommRing S] (f : R →+* S)
      (a : L.Total f), v f a = a.read s := by
  let w (p : X.Arg) (b : (L.modAt p).Frame) :=
    (b.pow d).coord.symm (v _ ⟨p.x,b⟩)
  have hw (p : X.Arg) (b : (L.modAt p).Frame) : (b.pow d).coord (w p b) = v _ ⟨p.x,b⟩ :=
    (b.pow d).coord.apply_symm_apply _
  obtain ⟨s,h⟩ := L.frameCtx.section_desc (L := L^d) w (by
    intro p q i b
    change ((L.transport i).pow d) (w p b) = w q ((L.transport i).frame b)
    apply (((L.transport i).frame b).pow d).coord.injective
    rw [hw, ← LineMod.Trans.frame_pow, ← LineMod.Trans.coord, hw]
    change _ = v _ (Total.mapTo ⟨p.x,b⟩ i.φ i.base.w i.comm)
    rw [Total.mapTo_eq,nat]) (by
    intro p b c
    change (L.modAt p).Frame at b c
    suffices ∀ a : pˣ, w p b = w p (a • b) from by
      rw [← c.ratio_smul b]; exact this _
    intro a
    apply ((a • b).pow d).coord.injective
    rw [hw,LineMod.Frame.smul_pow,LineMod.Frame.coord_smul,hw,← inv_pow,
      Units.val_pow_eq_pow_val,← hom]
    rfl)
  refine ⟨s, fun f a => ?_⟩
  let p := Sch.Arg.of a.point
  change _ = (a.frame.pow d).coord (s.atArg p)
  rw [h p a.frame]
  exact (hw p a.frame).symm


lemma read_bijective (d : ℕ) :
    Function.Bijective (P.read (d := d)) := by
  constructor
  · intro s t h
    apply LineBundle.Section.ext_read
    intro S _ _ f u
    rw [← read_geo,← read_geo,h]
  intro s
  let v {S : Type} [CommRing S] (f : Qbar →+* S) (u : P.line.Total f) :=
    s.val f (P.geo f u)
  obtain ⟨t,ht⟩ := descend_total (d := d) P.line v (by
    intro S T _ _ f g i h u
    unfold v
    simpa using s.homogeneous f g i (fun x _ => DFunLike.congr_fun h x)
      (by subst g; rfl) (P.geo f u) (P.geo g (P.line.mapTotal i h u))
      rfl 1 (by simp [geo_coord])) (by
    intro S _ f u a
    exact s.homogeneous f f (.id _) (fun _ _ => rfl) rfl _ _
      (P.bar.map_id u.point) a⁻¹ (fun k => Total.smul_coord u a (P.z k)))
  refine ⟨t, ?_⟩
  have e : @(P.read t).val = @s.val := by
    funext S _ f u
    obtain ⟨u,rfl⟩ := (P.geo f).surjective u
    exact (P.read_geo t f u).trans (ht f u).symm
  generalize P.read t = s' at *
  cases s
  cases s'
  cases e; rfl

end Pencil
end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC
