module

public import OAI.NumberTheory.Langlands.Display
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WeightAtlas
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.OrbitLaw
public import OAI.NumberTheory.Langlands.AG.ChartedClosedPts
public import OAI.NumberTheory.Langlands.AG.ECy.Top

namespace OAI.NumberTheory.Langlands.AG.ECy
open Space

variable {k : Type} [Field k] [BM (Space k)] [Biv (Space k)] [ChartChow k] [ChartDimAPI k] [ECyAPI k]
  {X : Space k} {n : ℤ}

lemma perch_scale (hx : Charted X) (hd : DimLE X n) (hi : IrreducibleSpace X.Pt)
    (ht : ∃ x : X.Pt, HasDim x n) {c : ECy X n} (hc : c ≠ 0) (z : ECy X n) :
    ∃! q : ℚ, z = q • c := by
  have := hx.quasiSober
  have := hx.t0
  obtain ⟨x,h⟩ := ht
  have one (y : X.Pt) (hy : HasDim y n) : genericPoint X.Pt = y := by
    apply Inseparable.eq
    apply (genericPoint_specializes y).antisymm
    exact Cup.top_min hd hy (genericPoint_specializes y)
  have hn : c.coeff x ≠ 0 := by
    intro a
    refine hc (ext_coeff hx hd fun y hy => ?_)
    rw [(one y hy).symm.trans (one x h), a,map_zero]
  refine ⟨z.coeff x / c.coeff x, ext_coeff hx hd (fun y hy => ?_), ?_⟩
  · rw [(one y hy).symm.trans (one x h),map_smul,smul_eq_mul, div_mul_cancel₀ _ hn]
  intro q hq
  change z = q • c at hq
  rw [hq,map_smul,smul_eq_mul,mul_div_cancel_right₀ _ hn]

end OAI.NumberTheory.Langlands.AG.ECy
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid
open _root_.CategoryTheory AG Space MeasureTheory

variable {R : Roster} [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [ChartChow R.k] [Good (pt R.k)]
  {S : Shape R} {D : Setting R} {O : Layer S} [ChartDimAPI R.k] [ECyAPI R.k] [Reading.Steam R.k]
  [NeZero O.level] [S.OrbitLaw] [R.Valid]
  {X : Space R.k} {f : X ⟶ O.sp}
  {C : Cadastre S} {r : Reading D O}

lemma Display.perch_root {t : Display f} (e : t.Perch) (h : C.Valid)
    (b : Badge S (baseAlg R.k)) (x) (hx : b.low O.level = t.raw.app x) :
    t.Rooted C r b := by
  have hs := Shape.OrbitLaw.stabilizer b
  have hv : 0 < R.Haar.real b.stabilizer :=
    ENNReal.toReal_pos (hs.2.measure_pos _ ⟨_,b.stabilizer.one_mem⟩).ne'
      hs.1.measure_lt_top.ne
  obtain ⟨⟨c,hc⟩,w⟩ := h e.thinA e.irredA b x hx
  let m := (S.rawDegree _).mass t.raw
  have nz (c) (hc : C t.raw b c) : c ≠ 0 := by
    rintro rfl
    have : (0 : ℝ) < m 0 := (w 0 hc).symm ▸ one_div_pos.mpr hv
    exact this.ne (map_zero m).symm
  refine ⟨hs,hv,?ev,⟨c,hc,?unique⟩,fun hc => nz _ hc,?prop⟩
  case ev =>
    let : PerfectRing (baseAlg R.k) R.p := inferInstanceAs (PerfectRing R.k R.p)
    have hl : IsLocallyConstant (r.lands b) := fun s =>
      isOpen_iff_forall_mem_open.mpr fun d hd => ⟨{e | r.lands b e = r.lands b d},
        fun a (ha : r.lands b a = _) => show r.lands b a ∈ s from ha.symm ▸ hd,
        r.lc b.inspector _, rfl⟩
    exact ⟨isOpen_compl_iff.mp (hl (Set.range t.sp.app)ᶜ),hl (Set.range t.sp.app)⟩
  case unique =>
    intro d hd
    obtain ⟨q,hq,_⟩ := ECy.perch_scale e.thinA.charted e.thinA.dim e.irredA e.topA (nz _ hc) d
    change d = q • c at hq
    have H : (q : ℝ) = 1 := by
      apply mul_right_cancel₀ (one_div_pos.mpr hv).ne'
      calc
        _ = m (q • c) := by rw [map_smul,w c hc,Rat.smul_def]
        _ = _ := by rw [← hq,w d hd,one_mul]
    rw [hq,show q = 1 by exact_mod_cast H,one_smul]
  case prop =>
    intro c hc z
    refine ECy.perch_scale e.thinB.charted e.thinB.dim e.irredB e.topB ?_ _
    obtain ⟨y,hy⟩ := ECy.exists_coeff e.thinA.charted e.thinA.dim fun _ => 1
    have hpos : y.Positive := fun a ha => by rw [hy a ha]; exact zero_lt_one
    have hp := ECy.pull_positive_steam e.thinA.charted e.thinB.charted
      e.etale e.thinA.dim hpos
    obtain ⟨q,eq,_⟩ := ECy.perch_scale e.thinA.charted e.thinA.dim e.irredA e.topA (nz _ hc) y
    change y = q • c at eq
    intro hz
    rw [eq,map_smul,hz,smul_zero] at hp
    obtain ⟨a,ha⟩ := e.topB
    exact (hp a ha).ne (map_zero _).symm


public lemma Display.visible [WeightAtlasAPI R] {t : Display f} (e : t.Perch) (h : C.Valid) :
    t.Visible C r := by
  refine ⟨e.thinA,e.thinB,e.irredA,e.irredB,e.topA,e.topB,e.topX,e.proper,e.etale,?_,?_,
    fun hb => perch_root e h _ _ hb⟩
  · have := e.irredA
    obtain ⟨x,_⟩ := e.thinA.charted.exists_ratPt isClosed_univ.isLocallyClosed Set.univ_nonempty
    exact ⟨x⟩
  · intro x
    obtain ⟨i,hi⟩ := WeightAtlasAPI.inspect (t.raw.app x)
    obtain ⟨b,hb⟩ := Shape.OrbitLaw.through e.thinA.charted e.thinA.dim
      e.thinA.closed e.thinA.stable x _ hi
    exact ⟨b, by rw [Badge.low,hb,hi]⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid
