module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Arena.Field
public import OAI.NumberTheory.Langlands.WireSys.Attained
public import OAI.NumberTheory.Langlands.TFun
import OAI.NumberTheory.Langlands.WireSys.Extend

/-!
# The attained field hull

The PP-approximable cuts on the word field form a wire subsystem.
Its attainment closure is a detector when it contains all cuts; use
countable battery packing to pass from attainment to stability.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.RC

open scoped Ac
open WireSys

variable {N : Ac.{0}} [Tensor N]

/-- Countable common spectators. -/
@[expose] def Stock (W : WireSys N) : Prop :=
  ∀ ⦃ι : Type⦄ [Countable ι] (X : ι → N), (∀ i, 0 < W.mass (X i)) →
    ∃ Y, W.mass Y = 1 ∧ ∀ i, FitsIn (X i) Y

variable {W : WireSys N} {U : W.Sub} {X : N}

private theorem transport {p : W.pred X} {Y Z : N} (hz : W.mass Z = 1)
    {q : W.pred (X ⊗ₒ Y)} (hq : U.mem q) {ε : ℝ}
    (d : dist (W.ten.cyl Y p) q < ε * W.mass Y)
    (k : FitsIn Y Z) :
    ∃ r, U.mem r ∧ dist (W.ten.cyl Z p) r < ε := by
  obtain ⟨B,⟨e⟩⟩ := k
  have he := W.mass_iso e
  rw [W.mass_tensor,hz] at he
  have hb : 0 < W.mass B := pos_of_mul_pos_right (he.symm ▸ zero_lt_one)
    (W.mass_nonneg Y)
  refine ⟨_,U.map (X ◁ₐ e.hom) (U.map (tAssoc _ _ _).hom (U.cyl B hq)),?_⟩
  rw [← W.ten.cyl_iso e]
  change dist (W.map ((tLeft X).iso e).hom _) (W.map ((tLeft X).iso e).hom _) < _
  rw [W.dist_map_hom, ← W.ten.cyl_assoc, W.dist_map_hom, W.dist_cyl]
  exact (mul_lt_mul_of_pos_right d hb).trans_eq (by rw [mul_assoc,he,mul_one])

theorem Stock.stable (h : Stock W)
    (closed : ∀ Y, IsClosed {q : W.pred Y | U.mem q})
    {p : W.pred X} (hp : U.attain.mem p) :
    ∃ Z, W.mass Z = 1 ∧ U.mem (W.ten.cyl Z p) := by
  obtain ⟨ε,_,hε,he⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose Y q hy hq d using fun n => Sub.mem_attain_iff.mp hp (ε n) (hε n)
  obtain ⟨Z,hz,k⟩ := h Y hy
  refine ⟨Z,hz,(closed _).closure_subset (Metric.mem_closure_iff.mpr ?_)⟩
  intro δ hδ
  obtain ⟨n,hn⟩ := (he.eventually (gt_mem_nhds hδ)).exists
  obtain ⟨r,hr,e⟩ := transport hz (hq n) (d n) (k n)
  exact ⟨r,hr,e.trans hn⟩

namespace Arena

variable {I L K : Ac.{0}} [Tensor I] [Tensor L] [Tensor K]
  [Abel K] [Measured K] [TensorMeasured K]
  {i : TFun N I} {l : TFun N L} (k : Arena i l K)


abbrev sys := k.wire.wireSys

def raw : k.sys.Sub where
  mem {X} p := k.field.approxClosed.mem (X := k.inside X) p
  top := k.field.approxClosed.top
  bot := k.field.approxClosed.bot
  sup := k.field.approxClosed.sup
  inf := k.field.approxClosed.inf
  map f := k.field.approxClosed.map (k.inside.map f)
  pre f := k.field.approxClosed.pre (k.inside.map f)
  cyl V {_ _} hp := (k.field.mem_approxClosed _).mpr
    (k.cyl ((k.field.mem_approxClosed _).mp hp) V)

theorem mem_raw (p : k.sys.pred X) :
    k.raw.mem p ↔ k.field.Approximable (X := k.inside X) p :=
  k.field.mem_approxClosed _

private theorem closed (X : N) : IsClosed {p : k.sys.pred X | k.raw.mem p} := by
  have e (p : k.field.rankPP.pred (k.inside X)) :
      k.raw.mem (X := X) p ↔ p ∈ closure {q | k.field.rankPP.Presented q} :=
    (k.mem_raw p).trans (k.field.approximable_iff_closure p)
  change IsClosed {p : k.field.rankPP.pred (k.inside X) | k.raw.mem (X := X) p}
  simp_rw [e]
  exact isClosed_closure

abbrev hull := k.raw.attain

theorem sys_mass (X) : k.sys.mass X = len K (k.wire X) :=
  mass_ofCategory ..

theorem stable_of_hull (h : Stock k.sys)
    {p : k.sys.pred X} (hp : k.hull.mem p) : k.Stable (X := X) p := by
  obtain ⟨Z,hz,hp⟩ := h.stable k.closed hp
  exact ⟨⟨Z,(k.sys_mass Z).symm.trans hz⟩,(k.mem_raw _).mp hp⟩

private theorem directed (h : Stock k.sys) : AF.Amp.DirectedFamily k.amp := by
  intro ι _ X
  obtain ⟨Y,hy,hf⟩ := h (fun i => (X i).val)
    (fun i => by rw [k.sys_mass,(X i).property]; exact zero_lt_one)
  exact ⟨⟨Y,(k.sys_mass Y).symm.trans hy⟩,fun i => k.amp_le _ _ (hf i)⟩

theorem detects [CaptureAPI] [RankGenerationAPI]
    (obj : ∀ X Y : K, ∃ (a : K) (x y : N), 0 < len K a ∧
      Nonempty (IsoA (X ⊗ₒ a) (k.wire x)) ∧ Nonempty (IsoA (Y ⊗ₒ a) (k.wire y)))
    (h : Stock k.sys)
    (full : k.hull = ⊤) :
    k.field.Detects :=
  (k.covered obj (k.directed h) (fun _ _ => k.stable_of_hull h (by rw [full]; trivial))).detects

end Arena
end OAI.NumberTheory.Langlands.ArithmeticShtukas.RC
