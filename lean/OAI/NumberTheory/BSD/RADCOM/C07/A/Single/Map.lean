module
public import OAI.NumberTheory.BSD.RADCOM.C07.A.Single.Basic
import OAI.NumberTheory.BSD.RADCOM.Rank.On.Window
import OAI.NumberTheory.BSD.RADCOM.C04.Fan.Map

/-!
# Transport of grids and single pairs

`Frame.Transfer`: an interval map carrying grid, packets and scaling lengths.
Then `.regular`, `.law`.
-/

@[expose] public section
noncomputable section
open Set
namespace OAI.NumberTheory.BSD.RADCOM.Cones

variable {Λ L M : Type*} [Lattice L] [Lattice M]
  {B A : Box} {r : L → ℝ} {r' : M → ℝ}
  {f : L → M} {k m : ℝ}

namespace Grid
variable {g : Grid L} {g' : Grid M}

theorem Basic.map (h : g.Basic B) (cf : g.Carries g' B f)
    (hf : LatMapOn g.lo g.hi g'.lo g'.hi f) :
    g'.Basic B where
  bound _ hA := by rw [← cf.box hA]; exact hf.mem (h.bound hA)
  root := by rw [← cf.box le_rfl, h.root, cf.lo]
  zero _ hA eq := by rw [← cf.box hA, h.zero hA eq, cf.hi]
  anti _ _ h₁ h₂ := by
    rw [← cf.box h₂, ← cf.box (h₁.trans h₂)]
    exact hf.mono (h.bound h₂) (h.bound (h₁.trans h₂)) (h.anti h₁ h₂)
  split_inf _ _ _ hA s := by
    have hl := s.left.trans hA
    have hr := s.right.trans hA
    rw [← cf.box hl, ← cf.box hr, ← hf.inf (h.bound hl) (h.bound hr), h.split_inf hA s,
      cf.box hA]
  split_sup _ _ _ hA s := by
    have hl := s.left.trans hA
    have hr := s.right.trans hA
    rw [← cf.box hl, ← cf.box hr, ← hf.sup (h.bound hl) (h.bound hr), h.split_sup hA s,
      cf.hi]

theorem Uniform.map (u : g.Uniform B r m) (h : g.Basic B) (cf : g.Carries g' B f)
    (hf : ScaleOn g.lo g.hi r g'.lo g'.hi r' f k) :
    g'.Uniform B r' (k * m) where
  nonneg := mul_nonneg hf.nonneg u.nonneg
  mass _ hA := by
    rw [← cf.box hA, ← cf.hi, hf.sub (right_mem_Icc.mpr h.lo_hi) (h.bound hA),
      u.mass hA, mul_assoc]

end Grid

namespace Single.Frame
variable [SupSet L] [InfSet L] [SupSet M] [InfSet M]

structure Transfer (F : Frame Λ L) (G : Frame Λ M) (B : Box)
    (r : L → ℝ) (r' : M → ℝ) (m a c : ℝ) (f : L → M) (k : ℝ) : Prop where
  reg : F.Regular B r m a c
  carries : F.Carries G B f
  scale : ScaleOn F.lo F.hi r G.lo G.hi r' f k
  target : IsRankOn G.lo G.hi r'

variable {F : Frame Λ L} {G : Frame Λ M} {a c : ℝ}
  (t : F.Transfer G B r r' m a c f k)
namespace Transfer
include t

theorem regular : G.Regular B r' (k * m) a c where
  grid := t.reg.grid.map t.carries.toCarries t.scale.toLatMapOn
  isRank := t.target
  mass := t.reg.mass.map t.reg.grid t.carries.toCarries t.scale
  fans := t.reg.fans.map t.scale.toLatMapOn t.carries.y t.carries.z
  stable_y _ hA := by
    rw [← t.carries.box hA]
    exact t.reg.fans.left.map_stable t.scale.toLatMapOn t.carries.y (t.reg.stable_y hA)
  stable_z _ hA := by
    rw [← t.carries.box hA]
    exact t.reg.fans.right.map_stable t.scale.toLatMapOn t.carries.z (t.reg.stable_z hA)

/-- Track interval membership and image together. -/
def Maps (_t : F.Transfer G B r r' m a c f k) (x : L) (x' : M) : Prop :=
  x ∈ Icc F.lo F.hi ∧ f x = x'

namespace Maps
variable {t} {x y : L} {x' y' : M}

theorem mem (hx : t.Maps x x') : x ∈ Icc F.lo F.hi := hx.1
theorem eq (hx : t.Maps x x') : f x = x' := hx.2

theorem inf (hx : t.Maps x x') (hy : t.Maps y y') : t.Maps (x ⊓ y) (x' ⊓ y') :=
  ⟨inf_mem_Icc hx.1 hy.1, by rw [t.scale.inf hx.1 hy.1, hx.2, hy.2]⟩
theorem sup (hx : t.Maps x x') (hy : t.Maps y y') : t.Maps (x ⊔ y) (x' ⊔ y') :=
  ⟨sup_mem_Icc hx.1 hy.1, by rw [t.scale.sup hx.1 hy.1, hx.2, hy.2]⟩

theorem le (hx : t.Maps x x') (hy : t.Maps y y') (h : x ≤ y) : x' ≤ y' := by
  rw [← hx.2, ← hy.2]
  exact t.scale.toLatMapOn.mono hx.1 hy.1 h

theorem sub (hx : t.Maps x x') (hy : t.Maps y y') :
    r' x' - r' y' = k * (r x - r y) := by
  rw [← hx.2, ← hy.2]
  exact t.scale.sub hx.1 hy.1

end Maps

variable {s : Side} {g : Λ} {d y z : ℝ} {P : Price} {D : Cell}

theorem box (hA : A ≤ B) : t.Maps (F.box A) (G.box A) :=
  ⟨t.reg.grid.bound hA, t.carries.box hA⟩

theorem packet : t.Maps (F.packet s g d) (G.packet s g d) := by
  refine ⟨(t.reg.fan s).mem .., ?_⟩
  cases s
  · exact t.carries.y ..
  exact t.carries.z ..

theorem slab (hA : A ≤ B) : t.Maps (F.slab s g d A) (G.slab s g d A) :=
  (t.box hA).sup t.packet

theorem rect (hA : A ≤ B) : t.Maps (F.rect g y z A) (G.rect g y z A) :=
  (t.slab (s := .vert) hA).sup (t.packet (s := .horiz))

theorem pack (hA : A ≤ B) {I : Finset Λ} {u v : Λ → ℝ} :
    t.Maps (F.pack I u v A) (G.pack I u v A) := by
  refine ⟨t.reg.nested_pack.mem t.reg.grid hA, ?_⟩
  rw [t.reg.pack_eq hA, t.regular.pack_eq hA, t.scale.toLatMapOn.fmeet,
    t.carries.hi]
  · exact fmeet_congr (fun _ _ => (t.rect hA).eq)
  · exact right_mem_Icc.mpr t.reg.isRank.le
  · exact fun _ _ => (t.rect hA).mem

theorem span (hA : A ≤ B) {test : Λ → ℝ → ℝ → Prop} :
    t.Maps (F.span P test A) (G.span P test A) := by
  refine ⟨t.reg.nested_span.mem t.reg.grid hA, ?_⟩
  unfold Frame.span
  rw [t.scale.map_sInf t.reg.isRank t.target (insert_nonempty ..)]
  · rw [image_insert_eq,t.carries.hi]
    congr 2
    ext
    constructor
    · rintro ⟨_, ⟨g,y,z,test,C,le,paid,rfl⟩,rfl⟩
      exact ⟨g,y,z,test,C,le,paid,(t.rect (le.trans hA)).eq⟩
    · rintro ⟨g,y,z,test,C,le,paid,rfl⟩
      exact ⟨_, ⟨g,y,z,test,C,le,paid,rfl⟩, (t.rect (le.trans hA)).eq⟩
  · rintro _ (rfl | ⟨g,y,z,_,_,le,_,rfl⟩)
    · exact right_mem_Icc.mpr t.reg.isRank.le
    · exact (t.rect (le.trans hA)).mem

theorem cone (hA : A ≤ B) : t.Maps (F.cone P A) (G.cone P A) := t.span hA

theorem triangle (hA : A ≤ B) : t.Maps (F.triangle P g A) (G.triangle P g A) := t.span hA

theorem strip (hA : A ≤ B) : t.Maps (F.strip P s g d A) (G.strip P s g d A) := t.span hA

theorem cell (hD : D.box ≤ B) {x : Box → L} {x' : Box → M}
    (hx : t.Maps (x D.box) (x' D.box)) :
    t.Maps (F.onCell x D) (G.onCell x' D) :=
  (t.box (D.floor_le.trans hD)).inf hx

theorem amount (hD : D.box ≤ B) {x : Box → L} {x' : Box → M}
    (hx : t.Maps (x D.box) (x' D.box)) :
    G.amount r' x' D = k * F.amount r x D :=
  (t.box (D.floor_le.trans hD)).sub (t.cell hD hx)

theorem touch (hD : D.box ≤ B) :
    t.Maps (F.touch P s g d D) (G.touch P s g d D) :=
  (t.cell hD (t.cone hD)).sup (t.cell hD (t.slab hD))

theorem discount (hD : D.box ≤ B) :
    F.Discount D P s g d → G.Discount D P s g d :=
  ((t.cell hD (t.cone hD)).inf (t.cell hD (t.slab hD))).le (t.cell hD (t.triangle hD))

theorem touchRank (hD : D.box ≤ B) :
    F.TouchRank r m a c D P s g d → G.TouchRank r' (k*m) a c D P s g d := by
  unfold TouchRank
  intro h
  rw [(t.box (D.floor_le.trans hD)).sub (t.touch hD), h, mul_assoc]

theorem direct (h : F.Direct B r m a c) : G.Direct B r' (k*m) a c := by
  intro D hD d I y z pk g hg
  apply Eq.trans (t.amount hD (x := fun A => F.slab .vert g d A ⊓ F.pack I y z A)
    ((t.slab hD).inf (t.pack hD)))
  rw [h hD pk hg]
  ring

theorem law (h : F.Law B r m a c) : G.Law B r' (k*m) a c where
  direct := t.direct h.direct
  rank _ hD P hp := by rw [t.amount hD (t.cone hD), h.rank hD hp, mul_assoc]
  generation _ hA _ hp _ hu := by
    rw [← (t.span hA).eq, ← (t.cone hA).eq, h.generation hA hp hu]
  tangent _ hD _ hp _ g _ hd hs := by
    obtain ⟨tr,le,disc⟩ := h.tangent hD hp g hd hs
    exact ⟨t.touchRank hD tr, (t.cell hD (t.strip hD)).le (t.touch hD) le, t.discount hD disc⟩
  vertical _ hD _ hp g _ hd hs := by
    obtain ⟨disc,tr⟩ := h.vertical hD hp g hd hs
    exact ⟨t.discount hD disc, fun hq => t.touchRank hD (tr hq)⟩

end Transfer
end Single.Frame
end OAI.NumberTheory.BSD.RADCOM.Cones
