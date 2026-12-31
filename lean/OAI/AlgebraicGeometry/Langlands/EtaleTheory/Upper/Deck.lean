module
import OAI.NumberTheory.Langlands.AG.SpaceOpen
import OAI.NumberTheory.Langlands.CategoryTheory.IsPullback.PointPullback

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Upper.Plane
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Upper.Chorus
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Upper.Color
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Tower.Scalar

/-! Artin–Schreier augmentation on a double affine space. -/

set_option autoImplicit false

public section
noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Upper
open CategoryTheory NumberTheory.Langlands.AG Space Site

lemma scalar_rank (ℓ : ℕ) [Fact ℓ.Prime] :
    Module.finrank ℚ_[ℓ] (Tower.scalar ℓ).Q = 1 := by
  let e := LinearEquiv.ofBijective (LinearMap.toSpanSingleton ℚ_[ℓ] _ (Tower.qOne ℓ))
    (Tower.qOne_bijective ℓ)
  rw [← e.finrank_eq, Module.finrank_self]

variable {ℓ : ℕ} [Fact ℓ.Prime] (ι : ℚ_[ℓ] →+* ℂ)

lemma color_unit {Ω : Type} [Field Ω] [IsAlgClosed Ω] {p : ℕ} [Fact p.Prime] [CharP Ω p]
    {X : Spc} {n : ℕ} {x : spec Ω ⟶ X} (h : GFFixed p n x) :
    color ι (Adic.unit ℓ etale X) h = {1} := by
  rw [color, Adic.unit, Adic.gf_const]
  change spectrum ι (Tower.scalar ℓ).id.Q = _
  rw [Tower.id_Q, ← Module.End.one_eq_id]
  have := (Tower.scalar_sound ℓ).fg.Q
  simpa [scalar_rank] using spectrum_one ι (U := (Tower.scalar ℓ).Q)

namespace Chorus

lemma sound (p : ℕ) [Fact p.Prime] {V : Tower ℓ} (h : V.Sound) :
    (stage V p).Sound := by
  let f : (Index p → V.lim) →+ (stage V p).lim :=
    .mk' (fun x => ⟨fun n j => (x j).val n, fun n => funext fun j => (x j).compat n⟩)
      (by intros; rfl)
  have := h.free
  have := h.finite
  refine (Tower.sound_of f ?_ ?_).1
  · intro n x
    choose y hy using fun j => h.surj n (x j)
    exact ⟨y, funext hy⟩
  · intro n x hx
    choose y hy using fun j => h.ker n (x j) (congrFun hx j)
    exact ⟨y, funext hy⟩

end Chorus

namespace Disk

open NumberTheory.Langlands
open Spell Chorus Gm

variable (s : Disk)
abbrev deck := Bar (Bar s.base)
abbrev square := Lyn s.line


-- Convention: π square = t-projection; other = u.
def inc : s.deck ⟶ s.square :=
  Lyn.chart _ 0 ≫ Lyn.map (Lyn.chart _ 0)

def coord (X : Spc) : Func (Bar X) := Bar.T X

lemma coord_zbar {X : Spc} {R : Type} [CommRing R] (x : spec R ⟶ X) (u : R) :
    Func.test (zbar x u) (coord X) = u := by
  change ((zbar x u).app (𝟙 _)).2 () = _
  rw [zbar_val]

def blink : Spell s.p s.deck where
  a := (coord _) * Func.pull (Bar.π _) (coord _)
  zero := by
    let f : s.k →+* Func s.deck := Func.base (Bar.π _ ≫ Bar.π s.base)
    rw [← map_natCast f, CharP.cast_eq_zero, map_zero]

def face (u t : s.Ω) : spec s.Ω ⟶ s.deck := zbar (zbar s.x t) u

lemma face_inc (u t) : s.face u t ≫ s.inc = zeta (s.z t) u := by
  unfold face inc
  rw [← Category.assoc]
  exact zeta_map _ _ _

lemma blink_test (u t) : Func.test (s.face u t) s.blink.a = u * t := by
  unfold blink face
  simp only [map_mul, Func.test_pull, zbar_proj, coord_zbar]

@[expose] def bot : s.base ⟶ s.line := zeta (𝟙 _) 0

def lip : Bar s.base ⟶ s.deck := Bar.map (zbar (𝟙 _) 0)

lemma lip_inc :
    s.lip ≫ s.inc = Lyn.chart _ 0 ≫ Lyn.map s.bot := by
  unfold lip inc bot
  rw [← Category.assoc, ← Lyn.chart_map, Category.assoc, ← Lyn.map_comp]
  rfl

lemma lip_root : s.blink.Root s.lip 0 := by
  unfold Root blink lip
  rw [zero_pow s.primeVal.ne_zero, sub_zero]
  symm
  apply Func.test_ext
  intro R _ x
  simp only [map_zero, Func.test_pull, map_mul]
  apply mul_eq_zero_of_right
  rw [Category.assoc, Bar.map_π, ← Category.assoc]
  obtain ⟨φ, hx⟩ : ∃ φ : s.k →+* R, sp φ = x ≫ Bar.π _ := by exact ⟨_,sp_ringOfSpec _⟩
  rw [← hx, ← Func.test_sp, coord_zbar, map_zero]

lemma face_fixed {n} (u t : s.E n) :
    GFFixed s.p (s.d*n) (s.face u t) := by
  unfold GFFixed spGF face
  rw [zbar_pre, zbar_pre]
  exact congrArg₂ zbar (congrArg₂ zbar (s.x_fixed.mul n) ((memGF ..).mp t.prop))
    ((memGF ..).mp u.prop)


abbrev song (s : Disk) (ℓ : ℕ) := sing (Tower.scalar ℓ) s.blink

lemma song_spectrum {n} (u t : s.E n) :
    let S := color ι (s.song ℓ) (s.face_fixed u t)
    S.sum = (kernel s.p (u*t) : ℂ) ∧
    ∀ z ∈ S, z^s.p = 1 ∧ (z = 1 ↔ kernel s.p (u*t) ≠ -1) := by
  classical
  let y := seed s.p (u.val * t.val)
  have ey : y^s.p - y = (s.E n).subtype (u*t) := seed_eq ..
  let F := gFrob s.Ω s.p (s.d*n)
  let i := digit s.p (F y - y)
  have di : (i.val : s.Ω) = F y - y := by
    refine digit_eq ?_
    rw [← map_pow, ← map_sub, ey]
    exact (memGF ..).mp (u*t).prop
  have zero : i = 0 ↔ F y = y := by
    rw [← sub_eq_zero (a := F y), ← di, CharP.cast_eq_zero_iff _ s.p, ← ZMod.natCast_eq_zero_iff,
      ZMod.natCast_zmod_val]
  have k : kernel s.p (u*t) = (if i = 0 then (s.p:ℝ) else 0) - 1 := by
    rw [kernel_fixed _ _ (s.cardE n) ey]
    simp only [zero]; rfl
  have fr : (s.song ℓ).gf (s.face_fixed u t) = move (Tower.scalar ℓ) i := by
    ext m v
    refine (Spell.step s.blink (band s.p ((Tower.scalar ℓ).obj m))
      (s.face_fixed u t).step v).trans ?_
    change (band _ _).act (digit s.p (ringOfSpec (sp F.toRingHom)
      (seed _ (Func.test _ _)) - _)) v = _
    rw [ringOfSpec_sp, blink_test]
    rfl

  have := (Tower.scalar_sound ℓ).fg.Q
  have := (Chorus.sound s.p (Tower.scalar_sound ℓ)).fg.Q
  rw [color, fr]
  change let S := spectrum ι (move (Tower.scalar ℓ) i).Q
         S.sum = _ ∧ ∀ z ∈ S, _
  constructor
  · rw [spectrum_sum, trace_move _ (scalar_rank ℓ), k]
    split <;> simp
  · have hp : (s.p:ℝ) ≠ 0 := by exact_mod_cast s.primeVal.ne_zero
    have : kernel s.p (u*t) ≠ -1 ↔ i = 0 := by
      rw [k, Ne, sub_eq_iff_eq_add, neg_add_cancel]
      split
      · exact iff_of_true hp (by assumption)
      · exact iff_of_false (not_not_intro rfl) (by assumption)
    simp only [this]
    exact spectral _ (scalar_rank ℓ) i ι
abbrev fst : s.square ⟶ s.line := Lyn.map s.proj
abbrev snd : s.square ⟶ s.line := Lyn.π s.line
lemma pb : IsPullback s.fst s.snd s.proj s.proj := Lyn.pullback _

def swap : s.square ⟶ s.square := s.pb.lift s.snd s.fst s.pb.w.symm
lemma swap_fst : s.swap ≫ s.fst = s.snd := s.pb.lift_fst ..
lemma swap_snd : s.swap ≫ s.snd = s.fst := s.pb.lift_snd ..

instance : IsIso s.swap := by
  have e : s.swap ≫ s.swap = 𝟙 _ := s.pb.hom_ext
    (by rw [Category.assoc, swap_fst, swap_snd, Category.id_comp])
    (by rw [Category.assoc, swap_snd, swap_fst, Category.id_comp])
  exact ⟨s.swap,e,e⟩

lemma zeta_fst (u t) : zeta (s.z t) u ≫ s.fst = s.z u := by
  rw [fst, zeta_map, z_proj]; rfl
lemma zeta_swap (u t) : zeta (s.z u) t ≫ s.swap = zeta (s.z t) u := s.pb.hom_ext
  (by rw [Category.assoc, swap_fst, zeta_fst]; exact zeta_proj ..)
  (by rw [Category.assoc, swap_snd, zeta_fst]; exact (zeta_proj ..).symm)


lemma inc_open [LynFacts] : OpenImm s.inc :=
  ((Lyn.facts _).chart_open _).comp
    (((Lyn.facts _).chart_open _).base (Lyn.pullback _).flip)

lemma lyn_affine {X Y : Spc} (f : X ⟶ Y) :
    Set.range (ptMap (Lyn.chart X 0)) =
      ptMap (Lyn.map f) ⁻¹' Set.range (ptMap (Lyn.chart Y 0)) :=
  (Lyn.chart_square 0 f).flip.range_ptMap

lemma inc_range :
    Set.range (ptMap s.inc) =
      ptMap s.snd ⁻¹' s.chart ∩ ptMap s.fst ⁻¹' s.chart := by
  rw [inc, ptMap_comp', Set.range_comp, lyn_affine (Lyn.chart s.base 0),
    Set.image_preimage_eq_inter_range, (Lyn.pullback _).range_ptMap,
    lyn_affine s.proj, Set.inter_comm]
  rfl

lemma bot_fst : Lyn.map s.bot ≫ s.fst = 𝟙 _ := by
  rw [fst, ← Lyn.map_comp, bot, zeta_proj, Lyn.map_id]

lemma x_bot : s.x ≫ s.bot = s.z 0 := by
  rw [x, bot, zeta_pre, map_zero, Category.comp_id]; rfl

end Disk
end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Upper
