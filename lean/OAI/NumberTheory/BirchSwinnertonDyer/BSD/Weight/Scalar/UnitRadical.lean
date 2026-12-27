module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight.Scalar.PowerSquare
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight.Scalar.TrackAux
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Vectors
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.EtaleTopology

/-!
# Roots from characters

For an algebraic line bundle on a smooth connected quasi-projective X,
a mod-m character of the frame bundle primitive along one fiber gives an
m-th root on whose frames it dies. This version does not require choosing
a generator of the cohomology of the punctured plane.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory
open BSD.Common BSD.Plate BSD.Plate.Sing
open scoped Analytic

set_option backward.isDefEq.respectTransparency false

@[expose] public noncomputable section

namespace BSD.Weight.Scalar


abbrev Torus := QP.gm K

lemma torus_conn : ConnectedSpace (pts Torus) := by
  rw [conn_iff]
  exact ((GS.Gm K).space.probe (GeoOps.gmT K)).homeomorph.connectedSpace_iff.mp
    (inferInstanceAs (ConnectedSpace (Spec (.of (LaurentPolynomial K)))))

attribute [local instance] torus_conn prod_conn

def unitPt : PtsK Torus := Additive.ofMul (1 : Kˣ)

lemma map_unitPt {S : Type} [CommRing S] (s : K →+* S) :
    Torus.space.map (g := s) s rfl unitPt = Additive.ofMul (1 : Sˣ) :=
  congrArg Additive.ofMul (map_one (Units.map s.toMonoidHom))

open QP

variable {X Y : QP K} {m : ℕ}

def twPower (m : ℕ) : Torus ⟶ Torus := ⟨gpow K m⟩

lemma pb_mul {M : Type} [AddCommGroup M] {a : B Torus M}
    (d : (B Torus M).Deg 1 a) (u v : X ⟶ Torus) :
    pb (prodLift u v ≫ gmMul K) a = pb u a + pb v a := by
  have l : prodLift (𝟙 Torus) (Torus.const unitPt) ≫ gmMul K = 𝟙 _ := by
    refine QP.hom_ext (Sch.hom_ext fun {S} _ s z => ?_)
    change Additive.ofMul ((Additive.toMul z : Sˣ) *
      (Additive.toMul (Torus.space.map (g := s) s rfl unitPt) : Sˣ)) = z
    rw [map_unitPt]; exact congrArg Additive.ofMul (mul_one _)
  have r : prodLift (Torus.const unitPt) (𝟙 Torus) ≫ gmMul K = 𝟙 _ := by
    refine QP.hom_ext (Sch.hom_ext fun {S} _ s z => ?_)
    change Additive.ofMul ((Additive.toMul (Torus.space.map (g := s) s rfl unitPt) : Sˣ) *
      (Additive.toMul z : Sˣ)) = z
    rw [map_unitPt]; exact congrArg Additive.ofMul (one_mul _)
  rw [pb_comp, split_product unitPt unitPt ((pb (gmMul K)).deg₀ d),
    map_add, ← pb_comp, ← pb_comp _ (gmMul K), l, pb_id,
    ← pb_comp, ← pb_comp _ (gmMul K), r, pb_id]

lemma pb_power {M : Type} [AddCommGroup M] {a : B Torus M}
    (d : (B Torus M).Deg 1 a) (n : ℕ) :
    pb (twPower n) a = n • a := by
  induction n with
  | zero =>
    have e : twPower 0 = Torus.const unitPt := by
      refine QP.hom_ext (Sch.hom_ext fun {S} _ s z => ?_)
      exact (congrArg Additive.ofMul (pow_zero (Additive.toMul z : Sˣ))).trans
        (map_unitPt s).symm
    rw [e,pb_const _ _ d (by decide),zero_smul]
  | succ n ih =>
    have e : twPower (n+1) = prodLift (twPower n) (𝟙 Torus) ≫ gmMul K :=
      QP.hom_ext (Sch.hom_ext fun {S} _ _ z =>
        congrArg Additive.ofMul (pow_succ (Additive.toMul z : Sˣ) n))
    rw [e,pb_mul d,ih,pb_id,succ_nsmul]

def shift (m : ℕ) (Y : QP K) : Torus.prod Y ⟶ Torus.prod Y :=
  (twPower m).prod (𝟙 Y)

lemma shift_pb (m : ℕ) (Y : QP K) :
    PB (prodFst ..) (shift m Y) (twPower m) (prodFst ..) where
  w := rfl
  ext e e' := by
    have h := congrArg Prod.snd e'
    exact Prod.ext e h
  lift z w h := ⟨(z,w.2),rfl,Prod.ext h rfl⟩

lemma power_track [NeZero m] {a : B Torus (ZMod m)} (ha : FullChar a) :
    Tracks (twPower m) a := by
  have hp := NeZero.pos m
  let x := toCx unitPt
  refine track_of_pull ⟨gpow_finite hp,gpow_etale (isUnit_iff_ne_zero.mpr (by exact_mod_cast hp.ne'))⟩
    x m (ha.index x) (gpow_card hp (isUnit_iff_ne_zero.mpr (by exact_mod_cast hp.ne')) x) ?_
  rw [pb_power ha.deg, ← Nat.cast_smul_eq_nsmul (ZMod m), ZMod.natCast_self, zero_smul]

variable {L : LineBundle X.space}

def rot (u : Y ⟶ X.frames L) : Torus.prod Y ⟶ X.frames L := ⟨turnMap u.hom⟩

def vert (e : PtsK (X.frames L)) : Torus ⟶ X.frames L :=
  prodLift (𝟙 _) (Torus.const e) ≫ rot (𝟙 _)

lemma rot_vert (u : Y ⟶ X.frames L) (y : PtsK Y) :
    prodLift (𝟙 _) (Torus.const y) ≫ rot u = vert (u.hom.app _ y) :=
  QP.hom_ext (Sch.hom_ext fun s _ => congrArg (tw _) (u.hom.naturality s rfl y))

lemma rot_unit (u : Y ⟶ X.frames L) :
    prodLift (Y.const unitPt) (𝟙 _) ≫ rot u = u := by
  refine QP.hom_ext (Sch.hom_ext fun {S} _ s y => ?_)
  change tw (Additive.toMul (Torus.space.map (g := s) s rfl unitPt)) (u.hom.app s y) = _
  rw [map_unitPt]
  exact one_smul Sˣ _

/-- A based lift giving a pullback automatically satisfies the action law. -/
lemma rot_law [ConnectedSpace (pts Y)] {u : Y ⟶ X.frames L} (hu : u.hom.IsEtCover)
    {p : Torus.prod Y ⟶ Y} (h : PB p (shift m Y) u (rot u))
    (y : pts Y) (hy : p.hom.app cx (Additive.ofMul (1 : ℂˣ),y) = y) :
    Nonempty (PowerSquare m u.hom) := by
  let Z := Torus.prod (Torus.prod Y)
  let a : Z ⟶ Torus := prodFst ..
  let b : Z ⟶ Torus.prod Y := prodSnd ..
  let w := prodLift a (b ≫ prodFst ..) ≫ gmMul K
  let v : Z ⟶ Torus.prod Y := prodLift w (b ≫ prodSnd ..)
  let v' := prodLift a (b ≫ p)
  have eq : v ≫ p = v' ≫ p := by
    refine lift_ext_cover hu (.ofMul (1 : ℂˣ), .ofMul (1 : ℂˣ), y) ?_ ?_
    · rw [Category.assoc, Category.assoc, h.comm]
      refine QP.hom_ext (Sch.hom_ext ?_)
      rintro S _ s ⟨z,t,y⟩
      let z' : Sˣ := Additive.toMul z
      let t' : Sˣ := Additive.toMul t
      have k : u.hom.app s (p.hom.app s (t,y)) = tw (t'^m) (u.hom.app s y) :=
        congr($(h.w).app s (t,y))
      change tw ((z' * t')^m) (u.hom.app s y) = tw (z'^m) (u.hom.app s (p.hom.app s (t,y)))
      rw [k,mul_pow]
      exact mul_smul ..
    · change p.hom.app cx (Additive.ofMul ((1 : ℂˣ)*1), y) =
        p.hom.app cx (.ofMul (1 : ℂˣ),p.hom.app cx (.ofMul (1 : ℂˣ), y))
      rw [mul_one,hy,hy]
  exact ⟨⟨p.hom,h,fun {_ _ s} z t y =>
    congr($(eq).hom.app s (.ofMul z, .ofMul t, y))⟩⟩

lemma make_square [NeZero m] [ConnectedSpace (pts (X.frames L))]
    {a : B (X.frames L) (ZMod m)}
    (d : (B _ _).Deg 1 a) (e : PtsK (X.frames L)) (ha : FullChar (pb (vert e) a))
    {u : Y ⟶ X.frames L} (t : Tracks u a) : Nonempty (PowerSquare m u.hom) := by
  have := t.connected
  have := cover_surj t.cover
  obtain ⟨y,rfl⟩ := Sch.surjective_app_ac u.hom _ e
  have d' := (pb (rot u)).deg₀ d
  have h : FullChar (pb (rot u) a) :=
    FullChar.of_pb (prodLift (𝟙 _) (Torus.const y)) d'
      (by rw [← pb_comp,rot_vert]; exact ha)
  have h0 : pb u a = 0 := t.pull_zero (Set.mem_singleton _) d
  have eq := split_product unitPt y d'
  rw [← pb_comp _ (rot u),rot_vert,← pb_comp _ (rot u),rot_unit,h0,map_zero,add_zero] at eq
  have k : Tracks (shift m Y) (pb (rot u) a) := by
    rw [eq] at h ⊢
    exact base_track (shift_pb ..) (power_track ha) ha.deg h
  let y' := toCx y
  obtain ⟨p,hp,he⟩ := track_square t d h k (.ofMul (1 : ℂˣ),y') y' (by
    change _ = tw ((1 : ℂˣ)^m) (u.hom.app cx y')
    rw [one_pow]
    exact (one_smul ℂˣ _).symm)
  exact rot_law t.cover hp y' he

lemma frames_conn [ConnectedSpace (pts X)] (L : LineBundle X.space) :
    ConnectedSpace (pts (X.frames L)) := by
  let F := X.frames L
  let p := X.framesProj L
  have surj (x) : ∃ e, p.hom.app cx e = x := ⟨⟨x,Classical.ofNonempty⟩,rfl⟩
  have : Smooth p.hom.scheme.left := inferInstanceAs (Smooth L.framesProj.scheme.left)
  have q := (p.hom.isOpenMap_app cx).isQuotientMap (p.hom.continuous_app cx) surj
  rw [connectedSpace_iff_univ]
  refine q.isCoinducing.isConnected_preimage_of_isClosed ?_ isClosed_univ isConnected_univ
  intro x
  obtain ⟨⟨x,e⟩,rfl⟩ := surj x
  let f : pts Torus → pts F := fun z => (rot (𝟙 F)).hom.app cx (z,⟨x,e⟩)
  have hf : Continuous f := ((rot (𝟙 F)).hom.continuous_app cx).comp
    ((Torus.space.prodHomeo F.space cx).symm.continuous.comp (continuous_id.prodMk continuous_const))
  have he : p.hom.app cx ⁻¹' {x} = Set.range f := by
    apply Set.Subset.antisymm
    · rintro ⟨y,v⟩ hy
      change y = x at hy
      subst y
      exact ⟨.ofMul (v.ratio e), congrArg _ (v.ratio_smul e)⟩
    · rintro _ ⟨z,rfl⟩
      rfl
  exact he.symm ▸ isConnected_range hf

def radicalFrames (X : QP K) {L : LineBundle X.space} (N : Radical m L) :
    X.frames N.line ⟶ X.frames L := ⟨N.frames⟩

theorem unit_radical [NeZero m] [ConnectedSpace (pts X)]
    {a : B (X.frames L) (ZMod m)} (d : (B _ _).Deg 1 a)
    (e : PtsK (X.frames L)) (ha : FullChar (pb (vert e) a)) :
    ∃ N : Radical m L, pb (radicalFrames X N) a = 0 := by
  have := frames_conn L
  obtain ⟨Y,u,t⟩ := exists_tracking a
  have := t.connected
  have := cover_surj t.cover
  have := t.cover.etale
  obtain ⟨p⟩ := make_square d e ha t
  obtain ⟨N,g,hg⟩ := p.radical
  let v : X.frames N.line ⟶ Y := ⟨g⟩
  have h : pb u a = 0 := t.pull_zero (Set.mem_singleton _) d
  refine ⟨N,?_⟩
  rw [show radicalFrames X N = v ≫ u from QP.hom_ext hg.symm,pb_comp,h,map_zero]

section Extend

variable {R : Type} [CommRing R] [IsDomain R] [Algebra R K] [IsFractionRing R K]
    {Z : QP R} {M : LineBundle Z.space}

local notation "g" => algebraMap R K
local notation "G" => Z.bc g

theorem unit_radical_model (hR : DVRApprox R) [NeZero m] [ConnectedSpace (pts G)]
    {a : B ((G).frames (M.bc g)) (ZMod m)} (d : (B _ _).Deg 1 a)
    (e : PtsK ((G).frames (M.bc g))) (ha : FullChar (pb (vert e) a)) :
    ∃ N : Radical m M, pb (radicalFrames G (N.bc g)) a = 0 := by
  obtain ⟨N,hN⟩ := unit_radical d e ha
  obtain ⟨N',⟨i⟩⟩ := N.extend hR ((conn_iff G).mp inferInstance) (NeZero.pos m)
  obtain ⟨v,hv⟩ := i.frame_eq
  let p : (G).frames (N'.bc g).line ⟶ (G).frames N.line := ⟨v⟩
  have h : radicalFrames G (N'.bc g) = p ≫ radicalFrames G N := QP.hom_ext hv.symm
  exact ⟨N', by rw [h,pb_comp,hN,map_zero]⟩

end Extend

end BSD.Weight.Scalar

end
end OAI.NumberTheory.BirchSwinnertonDyer
