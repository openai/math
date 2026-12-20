module
public import OAI.NumberTheory.BSD.RADCOM.C02.Dusk.Banding

/-! # Placing full spectrum models at arbitrary centers -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Dusk

open OAI.NumberTheory.RankCircuits Chip Bose Filter Topology MeasureTheory Momentum Spectrum Virtual
open Real (exp)
open scoped Classical RealInnerProductSpace

variable {S : Scene} {p : Nat.Primes} {A : Type}
  [CommRing A] [Algebra (Cp p) A]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {u : Store S p A}
variable {r : S.Site} {T : Scene}


namespace Window
variable (W : Window r E)

def based (z : E) := W.c (W.o + z)

end Window

namespace Sat
variable {s : Sat u} {W W' : Window r E}

lemma Keeps.congr {t x} (h : s.Keeps W.c W.o t x)
    (e : W.based = W'.based) : s.Keeps W'.c W'.o t x := by
  intro f hf
  obtain ⟨a,h⟩ := h f hf
  exact ⟨a,h.weaken (.of_forall fun n => ⟨congrFun e.symm _,le_rfl⟩)⟩

variable (s)

lemma band_congr (e : W.based = W'.based) :
    s.band W = s.band W' := by
  ext U a
  constructor
  · intro h t ht
    obtain ⟨_,d,l,k⟩ := h t ht; exact ⟨_,d,l,k.congr e⟩
  · intro h t ht
    obtain ⟨_,d,l,k⟩ := h t ht; exact ⟨_,d,l,k.congr e.symm⟩

lemma proj_congr [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    (e : W.based = W'.based) : s.proj W = s.proj W' :=
  (show ∀ R R' : Set E → Submodule (Cp p) (s.D r), R = R' → ∀ (g : Grains R) (g' : Grains R'),
    g.e = g'.e from by rintro _ _ rfl _ _; rfl) _ _ (s.band_congr e) _ _

end Sat

/-- Placement of an auxiliary Scene around a point, preserving chart distances. -/
structure Place (r : S.Site) (T : Scene) where
  put : T.Site → S.Site
  put_zero : put 0 = r
  chart (F : Frame T) : IsChart (fun x => put (F.site x))

@[simps] def Place.window (q : Place r T) (F : Frame T) : Window r F.M :=
  ⟨fun x => q.put (F.site x), 0, q.chart F, by simpa [Frame.site] using q.put_zero⟩

def home {h : ℝ} (e : S.core h = r) : Place r S where
  put := Scene.shift h
  put_zero := by simpa [← Scene.core_zero, Scene.shift, Scene.core] using e
  chart F := by
    have g : (fun x => Scene.shift h (F.site x)) =
        (fun x => F.site (h • F.H + x)) :=
      funext fun x => by rw [add_comm]; exact (F.apt.site_shift x h).symm
    rw [g]
    exact (frame_isChart F).shift _

namespace Sat

variable (s : Sat u) (q : Place r T)

lemma band_cross {F G : Frame T} {U V}
    (h : Tandem false F G U V) :
    s.band (q.window F) U ≤ s.band (q.window G) V := by
  suffices ∃ t l, Plan U t ∧ Plan V l ∧ ∀ x,
      s.Keeps (q.window F).c 0 t x → s.Keeps (q.window G).c 0 l x by
    obtain ⟨_,_,p,d,k⟩ := this
    intro a ha
    obtain ⟨_,e,rfl,f⟩ := band_rep ha p
    exact (k _ f).band_mem _ d e
  induction h with
  | univ => exact ⟨_,_,.start,.start,fun _ _ => keeps_empty⟩
  | @cut _ _ _ x y b hx hy e _ ih =>
    obtain ⟨_,_,p,d,k⟩ := ih
    refine ⟨_,_,p.cut ⟨_,_,hx.dir⟩ hx,d.cut ⟨_,_,hy.dir⟩ hy, fun z hz => ?_⟩
    obtain ⟨⟨a,h⟩,l⟩ := keeps_insert.mp hz
    refine keeps_insert.mpr ⟨⟨a,h.weaken (.of_forall fun n => ⟨?_,le_rfl⟩)⟩, k _ l⟩
    change q.put (G.apt.site (0 + (n:ℝ) • y)) = q.put (F.apt.site (0 + (n:ℝ) • x))
    rw [zero_add, zero_add, G.apt.site_smul (by positivity), F.apt.site_smul (by positivity)]
    exact congrArg q.put (congrArg ((n:ℝ) • ·) e.symm)


lemma proj_fix_iff [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    (W : Window r E) {U} (h : IsCell U) {a} :
    s.proj W U a = a ↔ a ∈ s.band W U :=
  ⟨fun e => e ▸ (s.grains W).supported h a, (s.grains W).fixes h⟩

def action : Action T (Cp p) (s.D r) where
  e F := s.proj (q.window F)
  univ _ := (s.grains _).e_all
  empty _ := (s.grains _).e_empty
  cut _ _ _ _ h := (s.grains _).e_cut h
  inter _ _ _ h g := (s.grains _).e_inter h g
  one _ _ h g := (s.grains _).fixes h (band_one _ g)
  one_zero _ _ h g := (s.grains _).kills_away (fun _ => band_one _) h g
  mul _ _ _ _ h g i j _ _ ha hb := (s.grains _).fixes i
    (band_mul h g j ((s.proj_fix_iff _ h).mp ha) ((s.proj_fix_iff _ g).mp hb))
  cross h _ ha := (s.grains _).fixes h.symm.cell
    (s.band_cross q h ((s.proj_fix_iff _ h.cell).mp ha))

def room : Room T (Cp p) (s.D r) where
  act := s.action q
  contraction _ _ h := norm_proj _ h
  unit := s.norm_unit _
  power := s.power _
  ultra := s.ultra _

def model := (s.room q).model


open UniformSpace Completion

def dense : s.D r →ₐ[Cp p] (s.model q).A :=
  { coeRingHom with commutes' := fun x => (algebraMap_def _ _ x).symm }

@[simp] lemma norm_dense (x : s.D r) : ‖s.dense q x‖ = ‖x‖ := norm_coe x

lemma project_dense (F : Frame T) {U} (h : IsCell U) (x : s.D r) :
    (s.model q).act.e F U (s.dense q x) =
      s.dense q (s.proj (q.window F) U x) :=
  (s.room q).cut_coe h x

end Sat

variable (F : Frame S)

/-- The direct window. -/
@[simps] def direct (x : F.M) (e : F.site x = r) : Window r F.M :=
  ⟨F.site,x,frame_isChart F,e⟩

/-- A placement including chart F at x. -/
structure View (x : F.M) (r : S.Site) where
  T : Scene
  place : Place r T
  apt : T.Apt F.E
  site (z : F.M) : place.put (apt.site z) = F.site (x+z)

namespace View
variable {F} {x : F.M} (v : View F x r)

include v in
lemma here : F.site x = r := by simpa [v.place.put_zero] using (v.site 0).symm

abbrev base : Frame v.T := { E := F.E, apt := v.apt }

variable (s : Sat u)

abbrev model := s.model v.place
abbrev dense := s.dense v.place

lemma project_dense {U : Set F.M} (h : IsCell U) (a : s.D r) :
    (v.model s).act.e v.base U (v.dense s a) =
      v.dense s (s.proj (direct F x v.here) U a) := by
  have e : ((v.place.window v.base : Window r F.M)).based =
      (direct F x v.here).based := by
    funext z
    change v.place.put (v.apt.site (0+z)) = _
    rw [zero_add]; exact v.site z
  rw [← s.proj_congr e]
  exact s.project_dense _ v.base h a

end View

def homeView (h : ℝ) (e : S.core h = r) : View F (h • F.H) r where
  T := S
  place := home e
  apt := F.apt
  site z := by rw [add_comm]; exact (F.apt.site_shift z h).symm

/-! ## Existence at arbitrary centers -/


private abbrev solo (F : Frame S) [Nontrivial F.E] : Scene where
  Y := F.E
  IsApt {E} _ _ _ a := ∃ f : E →ₗᵢ[ℝ] F.E, a = f
  map_zero := by rintro _ _ _ _ _ ⟨f,rfl⟩; exact map_zero f
  map_smul := by rintro _ _ _ _ _ ⟨f,rfl⟩ t _ x; exact map_smul f t x
  sub := by
    rintro _ _ _ _ _ _ _ _ _ ⟨f,rfl⟩ g
    exact ⟨f.comp g,rfl⟩
  cover y := by
    obtain ⟨z,hz,h⟩ : ∃ z : F.E, z ≠ 0 ∧ (y = 0 ∨ y = z) := by
      by_cases e : y = 0
      · exact let ⟨_,h⟩ := exists_ne (0:F.E); ⟨_,h,.inl e⟩
      · exact ⟨_,e,.inr rfl⟩
    have n : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
    have g : ‖‖z‖⁻¹ • z‖ = 1 := by simp [norm_smul,n]
    refine ⟨_,⟨LinearIsometry.toSpanSingleton _ _ g,rfl⟩,‖y‖,?_⟩
    change ‖y‖ • ‖z‖⁻¹ • z = y
    rcases h with h|h
    · simp [h]
    · rw [h,smul_inv_smul₀ n]


lemma exists_view (x : F.M) (e : F.site x = r) : Nonempty (View F x r) := by
  rcases subsingleton_or_nontrivial F.E with h|h
  · obtain ⟨d,rfl⟩ : ∃ d : ℝ, x = d • F.H := by
      refine ⟨x.fst, ?_⟩
      rw [Frame.H, Scene.smul_up]
      show WithLp.toLp 2 x.ofLp = _
      exact congrArg _ (Prod.ext rfl (Subsingleton.elim ..))
    rw [Frame.H, Scene.smul_up, Frame.site, Scene.Apt.site_xy_zero] at e
    exact ⟨homeView F d e⟩
  let q : Place r (solo F) := {
    put := fun y => F.site (x + WithLp.toLp 2 y)
    put_zero := by simpa
    chart := by
      intro G w z
      have dist : dist (WithLp.toLp 2 (G.site w) : F.M) (WithLp.toLp 2 (G.site z))
          = dist w z := by
        obtain ⟨f,hf⟩ := G.apt.property
        rw [WithLp.prod_dist_eq_of_L2, WithLp.prod_dist_eq_of_L2]
        change Real.sqrt (_ + dist (G.apt.y _) (G.apt.y _) ^ 2) = _
        rw [hf, f.dist_map]; rfl
      rw [← dist]
      exact (frame_isChart F).shift x _ _
  }
  exact ⟨⟨_,q,⟨id,⟨LinearIsometry.id,rfl⟩⟩,fun _ => rfl⟩⟩

instance (x : F.M) : Nonempty (View F x (F.site x)) :=
  exists_view _ _ rfl
