module

public import OAI.GroupTheory.Langlands.GC.Kummer
public import OAI.GroupTheory.Langlands.GC.Restriction
import Mathlib.Tactic.FieldSimp

/-!
# Kummer cup via cyclic symbol
-/

public section

noncomputable section

namespace OAI.GroupTheory.Langlands.GC

open NumberTheory.Langlands

variable {n : ℕ}

def fracMap (n : ℕ) : ZMod n →+ QZ :=
  (divisible_QZ.exists_apply (1 : ZMod n) (QZ.frac n)
    (by rw [ZMod.addOrderOf_one,QZ.nsmul_frac])).choose

theorem fracMap_one : fracMap n 1 = QZ.frac n := by
  unfold fracMap
  exact (divisible_QZ.exists_apply (1 : ZMod n) (QZ.frac n)
    (by rw [ZMod.addOrderOf_one,QZ.nsmul_frac])).choose_spec

theorem fracMap_inj [NeZero n] : Function.Injective (fracMap n) := by
  refine (injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_
  have e : x.val • (1 : ZMod n) = x := by simp
  rw [← e,map_nsmul,fracMap_one,← addOrderOf_dvd_iff_nsmul_eq_zero,
    QZ.addOrderOf_frac n (NeZero.ne n)] at hx
  rw [← e,← addOrderOf_dvd_iff_nsmul_eq_zero,ZMod.addOrderOf_one]
  exact hx

namespace Line

variable {G : Type} [Group G] [TopologicalSpace G] {T : GMod G} (l : Line n T)

def char (y : T.H 1) : G →* Multiplicative QZ :=
  MonoidHom.mk' (fun g ↦ Multiplicative.ofAdd (fracMap n (l.b (l.triv.ev g y))))
    (fun g h ↦ by rw [GMod.Triv.ev_mul,map_add,map_add,ofAdd_add])

theorem char_add (y g) :
    (l.char y g).toAdd = fracMap n (l.b (l.triv.ev g y)) := by rfl

variable [NeZero n]

theorem char_one (y g) :
    l.char y g = 1 ↔ l.triv.ev g y = 0 := by
  rw [← Multiplicative.toAdd.injective.eq_iff,char_add,toAdd_one,
    map_eq_zero_iff _ fracMap_inj,map_eq_zero_iff _ l.b.injective]

theorem char_frac (y g) (k : ℤ) :
    (l.char y g).toAdd = k • QZ.frac n ↔ l.triv.ev g y = k • l.b.symm 1 := by
  rw [char_add,← fracMap_one,← map_zsmul,fracMap_inj.eq_iff,
    ← l.b.apply_symm_apply 1,← map_zsmul,l.b.injective.eq_iff]
  simp

def kernel (y : T.H 1) : OpenNormalSubgroup G where
  toSubgroup := (l.char y).ker
  isOpen' := by
    let := l.disc
    have : ((l.char y).ker : Set G) = (fun g ↦ l.triv.ev g y) ⁻¹' {0} :=
      Set.ext fun g ↦ l.char_one y g
    change IsOpen ((l.char y).ker : Set G)
    rw [this]
    exact (isOpen_discrete _).preimage (l.triv.continuous_ev _)
  isNormal' := inferInstance

theorem mem_kernel (y g) : g ∈ l.kernel y ↔ l.char y g = 1 := Iff.rfl

end Line

namespace KSeq

open CFT

variable [NeZero n] {K L : Type} [Field K] [CharZero K] [Field L]
  {M T : GMod (AbsGal K)} (c : KSeq n M) (l : Line n T)
  (e : GMod.Pair M T M) (he : ∀ x, e.mul x (l.b.symm 1) = x)

include he

theorem cup_symbol (a) (y) (f : Layer K L) (χ : f.Δ →* Multiplicative QZ)
    (h : ∀ g, χ (f.q g) = l.char y g) :
    c.i.H 2 (e.cup (show 1+1=2 by rfl) (c.κ a) y) +
      f.inflate (brSymbol f.base χ a.toMul) = 0 := by
  have hk (g : f.Δ) : n • (χ g).toAdd = 0 := by
    obtain ⟨g,rfl⟩ := f.surj g
    rw [h,l.char_add,← map_nsmul,← map_nsmul,l.kills,map_zero,map_zero]
  choose k hk using fun g ↦ QZ.eq_zsmul_frac (NeZero.ne _) (hk g)
  let r (g) : ℚ := k g • (1 / (n:ℚ))
  have hr (g) : QZ.ofRat (r g) = (χ g).toAdd :=
    (map_zsmul ..).trans (hk g).symm
  have carry' (g h) : carry r g h * n = k g + k h - k (g*h) := by
    apply Int.cast_injective (α := ℚ)
    rw [Int.cast_mul,Int.cast_natCast,Int.cast_sub,Int.cast_add,carry_spec χ r hr]
    simp only [r,zsmul_eq_mul]
    have : (n : ℚ) ≠ 0 := NeZero.ne _
    field_simp
  obtain ⟨b,x,hb,hx,ex,dx⟩ := c.exists_rep a
  obtain ⟨y,hy,rfl⟩ := T.cx.exists_cls y
  have dy (g) : T.eval1 y g = k (f.q g) • l.b.symm 1 := by
    have hy' := (l.char_frac (T.cx.cls y) g (k (f.q g))).mp (by rw [← h]; exact hk _)
    exact (GMod.evalH1_cls g (l.triv g) hy).symm.trans hy'
  have hz := e.cxPair.cycle (show 1+1=2 by rfl) hx hy
  rw [← ex,GMod.Pair.cup,Cx.Pair.cup_cls _ _ hx hy,GMod.Hom.H,Cx.Hom.h_cls _ hz,
    brSymbol_apply,← mk_symbolRep _ _ _ _ r hr,f.inflate_mk,
    ← (gm K).cx.cls_add (c.i.map.cycle hz) (f.d_lift _)]
  apply ((gm K).cls2_eq_zero (by rw [map_add,c.i.map.cycle hz,f.d_lift,zero_add])).mpr
  refine ⟨_,f.continuous_q (fun g ↦ k g • b),fun s t ↦ ?_⟩
  rw [map_add,Pi.add_apply,Pi.add_apply,GMod.eval2_map,e.eval2_mul_11,
    l.triv,dy,map_zsmul,map_zsmul,he,map_zsmul,dx,f.eval_lift]
  simp only [symbolRep]
  rw [f.elem_zpow,f.elem_base,show Additive.ofMul a.toMul = a from rfl]
  rw [← hb,← natCast_zsmul,← mul_smul,carry',sub_smul,add_smul,
    smul_sub, map_mul]
  abel

end KSeq

end OAI.GroupTheory.Langlands.GC
