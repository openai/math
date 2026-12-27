module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.POend.Middle.Middle
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.POend.Middle.Inscription
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.POend.Grove
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS.Ortho
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Limits
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Chorus
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.PlumeOps

/-!
# Middle Criteria via Post

Assuming `Inscription`, apply Post at a small open subgroup. This
gives exactly the setup of `Grove`. Translate the arithmetic
conclusions back to local statements.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.POend.Middle
open Matrix Filter Topology
open BSD.Ad.Door BSD.Common.TruncPath

variable {L : Latch} {t : Tip L.U} {a : Arc t.base L.one}
variable {d : Batch L t a} {b : Rotor d.I} {s : Split d.I}

lemma shrink {p : L.G → Prop} (hp : ∀ᶠ g in 𝓝 (1 : L.G), p g) :
    ∃ U : OpenSubgroup L.G, ∀ g : U, p g := by
  rw [nhds_subtype] at hp
  obtain ⟨T,hT,ht⟩ := mem_comap.mp hp
  obtain ⟨E,_,he⟩ := (krullTopology_mem_nhds_one_iff ..).mp hT
  exact ⟨OpenSubgroup.comap L.G.subtype continuous_subtype_val
    ⟨E.fixingSubgroup,E.fixingSubgroup_isOpen⟩, fun g => ht (he g.property)⟩

lemma still_Z (hs : Steady d b s) : s.Still (loopZ d b) := by
  apply Split.Still.unmap (Int.castRingHom ℚ) Int.cast_injective
  rw [loopZ,b.spin_map]
  exact ⟨hs.loop,hs.mid_loop⟩

lemma gal₂_map (g : L.G) :
    gal₂ d b g = (rep d b g).map (↑) :=
  (b.spin_map PadicInt.Coe.ringHom _).symm

lemma cast_inj : Function.Injective (fun x : ℤ_[2] => (x : ℚ_[2])) :=
  Subtype.val_injective

lemma stable_gal (hs : Steady d b s) :
    ∀ᶠ g in 𝓝 (1 : L.G), s.Stable (rep d b g) := by
  filter_upwards [hs.gal] with g hg
  rw [gal₂_map] at hg
  exact .unmap _ cast_inj (by simp) hg

variable {U : OpenSubgroup L.G}

lemma Y_eq (h : Rigid d b s U) (g : U) :
    Y d b s g = (middleRep d b s U h g).map (↑) := by
  rw [Y,gal₂_map]; rfl

lemma dead_of_rank {h : Rigid d b s U} {e : s.V → ℤ} {x}
    (hx : Rank.Dead (middleRep d b s U h) e x) :
    Dead d b s e x := by
  filter_upwards [U.mem_nhds_one] with g hg
  rw [show Y d b s g = _ from Y_eq h ⟨g,hg⟩]
  exact hx _

def Ready (q : d.J → Quill) (P : Post) (h : Rigid d b s U) : Prop :=
  P.For s d.w (fun z => b.read ℂ * d.frame q z) (middleRep d b s U h)

lemma ready (ins : Inscription) (hs : Steady d b s) (q : d.J → Quill)
    {p : L.G → Prop} (hp : ∀ᶠ g in 𝓝 (1 : L.G), p g) :
    ∃ U : OpenSubgroup L.G, ∃ h : Rigid d b s U, ∃ P : Post,
      (∀ g : U, p g) ∧ Ready q P h := by
  obtain ⟨U₀,h₀⟩ := ins d b s q (still_Z hs)
  obtain ⟨U,hu⟩ := shrink ((hp.and (stable_gal hs)).and U₀.mem_nhds_one)
  have h : Rigid d b s U := fun g => (hu g).1.2
  obtain ⟨P,hP⟩ := h₀ U (fun g hg => (hu ⟨g,hg⟩).2) h
  exact ⟨U,h,P,fun g => (hu g).1.1,hP⟩

def grove (hs : Steady d b s) {q : d.J → Quill} {P} {h : Rigid d b s U}
    (hp : Ready q P h) :
    Grove s b (middleRep d b s U h) where
  w := d.w
  B := d.BC
  M := d.monC
  F := d.F ∘ d.points q
  g := d.frame q
  P := P
  symmetric := by
    have adj := (d.opposed (d.points q 0)).polar.hermitian
    refine Eq.trans ?_ adj
    ext ⟨j,i⟩ ⟨k,l⟩
    rw [transpose_apply, conjTranspose_apply, Batch.BC]
    by_cases e : k = j
    · subst k
      simp [VHS.System.BC, VHS.extendMat]
    · rw [blockDiagonal'_apply_ne _ _ _ e, star_zero]
  cusp := d.cusp q
  still := by
    have := (still_Z hs).map (algebraMap ℤ ℂ)
    rw [loopZ,b.spin_map] at this
    exact this
  frame := Eventually.of_forall (d.ortho_frame q)
  opposed := Eventually.of_forall fun _ => d.opposed _
  post := hp

lemma pass_lower {F : VHS.Fil d.I} {r} {x}
    (hx : Hit b s (F r) (fun i => (x i : ℂ))) :
    Side.lower.Pass b F s.K (s.target x) r := by
  obtain ⟨y,hy,he,hf⟩ := hx
  exact ⟨y,(s.faces_lower ..).mpr ⟨hy,he⟩,hf⟩

lemma rational (ins : Inscription) (hs : Steady d b s)
    (e : s.V → ℤ) (x : s.V → ℚ_[2]) (hx : Dead d b s e x) :
    x ∈ Submodule.span ℚ_[2] {y | Dead d b s e y ∧
      ∃ z : s.V → ℚ, y = fun i => (z i : ℚ_[2])} := by
  obtain ⟨U,h,P,hx,hp⟩ := ready ins hs (fun _ => Quill.id) hx
  refine Submodule.span_mono ?_ ((grove hs hp).rational e x ?_)
  · rintro y ⟨hy,h⟩; exact ⟨dead_of_rank hy,h⟩
  · intro g
    rw [← Y_eq h]
    exact hx g

lemma calyx (ins : Inscription) (hs : Steady d b s)
    {e : s.V → ℤ} {q : d.J → Quill} {j : s.V}
    (hc : Calyx d b s e q j) :
    ∃ x, x ≠ 0 ∧ Dead d b s e x := by
  obtain ⟨U,h,P,-,hp⟩ := ready ins hs q (eventually_true _)
  suffices ∃ x ≠ 0, Rank.Dead (middleRep d b s U h) e x by
    obtain ⟨x,hx,hd⟩ := this
    exact ⟨x,hx,dead_of_rank hd⟩
  refine (grove hs hp).calyx e j ?_ ?_ ?_
  · exact hc.upper.mono fun _ h => Side.pass_upper e fun _ hx hf => h _ ⟨_,hx,rfl,hf⟩
  · exact fun _ => hc.zero_full.mono fun _ h => pass_lower (h _)
  · refine hc.special.mono ?_
    rintro z ⟨x,⟨y,hy,rfl,hf⟩,he⟩
    exact ⟨y,(s.faces_extra ..).mpr ⟨hy,by simpa using he⟩,hf⟩

lemma mod_four (d : Batch L t a) (b : Rotor d.I) :
    ∀ᶠ g in 𝓝 (1 : L.G), ∀ i j, 4 ∣ (rep d b g - 1) i j := by
  simp only [eventually_all]
  intro i j
  have hc : Continuous (rep d b) :=
    (continuous_const.mul d.cont_gal).mul continuous_const
  let f := fun g => ‖(rep d b g - 1) i j‖
  have hf : Continuous f := ((hc.sub continuous_const).matrix_elem i j).norm
  have h0 : f 1 < 1/4 := by simp [f]
  filter_upwards [(hf.tendsto 1).eventually (gt_mem_nhds h0)] with g hg
  have h := PadicInt.norm_le_pow_iff_mem_span_pow ((rep d b g - 1) i j) 2
  rw [Ideal.mem_span_singleton] at h
  norm_num at h
  exact h.mp hg.le

lemma marker (ins : Inscription) (hs : Steady d b s)
    {v : s.V} (hm : Marker d b s v) :
    ∃ x : s.V → ℚ_[2], x ≠ 0 ∧ x v = 0 ∧
      ∀ᶠ g in 𝓝 (1 : L.G), Y d b s g *ᵥ x = x := by
  let q : d.J → Quill := fun _ => Quill.id
  obtain ⟨U,h,P,hd,hp⟩ := ready ins hs q (hm.axis.and (mod_four d b))
  obtain ⟨u,hu⟩ := hm.other
  suffices ∃ x : s.V → ℤ_[2], x ≠ 0 ∧ x v = 0 ∧
      ∀ g, middleRep d b s U h g *ᵥ x = x by
    obtain ⟨x,nz,x0,hx⟩ := this
    refine ⟨fun i => x i, fun e => nz (funext fun i => ?_),by simp [x0],?_⟩
    · simpa using congrFun e i
    filter_upwards [U.mem_nhds_one] with g hg
    rw [Y_eq h ⟨g,hg⟩]
    exact funext fun i => ((PadicInt.Coe.ringHom.map_mulVec _ x i).symm.trans (by rw [hx]; rfl))
  refine (grove hs hp).marker u v hu ?_ ?_ ?_ ?_
  · intro g i
    have := (hd g).1 i
    rw [Y_eq h] at this
    constructor
    · apply cast_inj
      by_cases e : v = i <;> simpa [one_apply,e] using this.1
    · apply cast_inj
      by_cases e : i = v <;> simpa [one_apply,e] using this.2
  · exact Eventually.of_forall fun z => hm.isolated _
  · intro σ x
    change σ.Pass _ (VHS.limitFil d.w d.monC (d.F ∘ d.points q)) _ _ _
    rw [d.limit_eq]
    cases σ
    · exact pass_lower (hm.zero_full _)
    · refine Side.pass_upper _ (fun y hy hf => ?_)
      rw [hm.upper _ ⟨y,hy,rfl,hf⟩, dotProduct_zero]
  · intro g i j
    have h4 := (hd g).2 i.val j.val
    simp only [Matrix.sub_apply, one_apply, ← Subtype.ext_iff] at h4
    rw [Matrix.sub_apply, one_apply]
    exact h4

public theorem read_inscription (h : Inscription) : Principle :=
  fun hs => ⟨rational h hs,calyx h hs,marker h hs⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.POend.Middle
