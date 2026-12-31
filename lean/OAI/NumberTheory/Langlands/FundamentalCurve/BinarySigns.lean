module

public import OAI.NumberTheory.Langlands.FundamentalCurve.FarAssay
public import OAI.NumberTheory.Langlands.FundamentalCurve.Game.Double
public import OAI.NumberTheory.Langlands.FundamentalCurve.Meromorphic
public import OAI.NumberTheory.Langlands.FundamentalCurve.Game.CurveRules
import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Automatic

/-! # Signed binary orders and bracket test on a chart with horizon -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open Filter Topology

theorem DepthProbe.pass_iff {X R : Type} [TopologicalSpace X] (d : DepthProbe X R)
    {a : Pattern X} (ca : Continuous a) (z : R) :
    d.Pass a z ↔ DepthMargin a.carrier a (d.ν · z) := by
  constructor
  · intro p
    refine a.isCompact.induction_on ?_ ?_ ?_ ?_
    · exact ⟨∅, isOpen_empty, le_rfl, _, zero_lt_one, by simp⟩
    · rintro _ _ h ⟨_,o,q,w⟩
      exact ⟨_,o,h.trans q,w⟩
    · rintro _ _ ⟨_,o,r,_,e,u⟩ ⟨_,o',r',_,e',v⟩
      refine ⟨_,o.union o', Set.union_subset_union r r', _,lt_min e e',?_⟩
      rintro x (h|h)
      · exact le_trans (EReal.coe_le_coe (by gcongr; exact min_le_left ..)) (u x h)
      · exact le_trans (EReal.coe_le_coe (by gcongr; exact min_le_right ..)) (v x h)
    · intro x hx
      obtain ⟨t,tr,th⟩ := p x hx
      obtain ⟨s,sl,sr⟩ := exists_between tr
      obtain ⟨U,b,o,xu⟩ := mem_nhds_iff.mp
        ((ca.continuousAt.eventually (gt_mem_nhds sl)).and th)
      refine ⟨U, mem_nhdsWithin_of_mem_nhds (o.mem_nhds xu),U,o,le_rfl,_,sub_pos.mpr sr,fun y hy => ?_⟩
      obtain ⟨e,l⟩ := b hy
      change a y < s at e
      exact le_trans (EReal.coe_le_coe (by linarith)) l
  · rintro ⟨U,o,r,ε,e,u⟩ x hx
    obtain ⟨t,l,m⟩ := exists_between (lt_add_of_pos_right (a x) e)
    refine ⟨t,l,?_⟩
    filter_upwards [o.eventually_mem (r hx),
      ca.continuousAt.eventually (lt_mem_nhds (sub_lt_iff_lt_add.mpr m))] with y hy ht
    exact le_trans (EReal.coe_le_coe (sub_lt_iff_lt_add.mp ht).le) (u y hy)

namespace Game

open Context Sites TopologicalSpace Ground

variable {k : Type} [Field k] {G : Ground}
variable (g : Game G k) (p : Setoid (Fin 2)) {D : Display k}

/-- Chart on a test. -/
structure SquareChart (J : Marks G.Z D) where
  obj : D.Obj (g.origin (two G.Z p)).base
  ideals (a) : (J.ord a).on ⟨_, obj⟩ = g.graphIdeal p a

namespace SquareChart

variable {g p} {J : Marks G.Z D}
variable (C : g.SquareChart p J) (K : Compacts G.Z)
variable [G.Places]

abbrev test : D.Test := ⟨_, C.obj⟩

abbrev Sect := (J.patch K).sections C.test

local notation "R₂" => g.Chart (two G.Z p)
local notation "S" => C.Sect K
local notation "ι" => algebraMap R₂ S

/-- Evaluation after clearing denominators. -/
def Reads (z : S) (x : G.Z) (f : G.Far) (w : g.R) : Prop :=
  ∀ d y : R₂, z * ι d = ι y → w * g.look x f d = g.look x f y

open Classical in
def reading (z : S) (x : G.Z) (f : G.Far) : g.R :=
  if h : ∃ w, C.Reads K z x f w then h.choose else 0

def score (z : S) (x : G.Z) (f : G.Far) : EReal :=
  g.depth f.pt (C.reading K z x f) / f.duration x

/-- Meromorphic depth (at a germ). -/
def depth (γ : Ultrafilter G.Far) (z : S) (x : G.Z) : EReal :=
  (γ.map (C.score K z x)).lim

theorem Reads.mul {z : S} {x f w} (h : C.Reads K z x f w) (a : R₂) :
    C.Reads K (z * ι a) x f (w * g.look x f a) := by
  intro d y e
  rw [mul_assoc, ← map_mul] at e ⊢
  exact h _ _ e


variable {A : Arena G} {s : Scores A g.R}
variable (h : g.OperatorRules s)
variable {γ : Ultrafilter G.Far} (esc : γ.toFilter ≤ Far.escape G)

theorem tendsto (z : S) (x : G.Z) : Tendsto (C.score K z x) γ (𝓝 (C.depth K γ z x)) :=
  (γ.map _).le_nhds_lim

include h

theorem cut {z : S} {x : G.Z} {r : ℝ} :
    ↑r ≤ C.depth K γ z x ↔ ∀ ε : ℝ, 0 < ε → ∀ᶠ f : G.Far in γ,
      ↑(f.duration x * (r - ε)) ≤ s.depth (A.inc f.pt) (C.reading K z x f) := by
  have e (f : G.Far) (t : ℝ) : ↑t ≤ C.score K z x f ↔
      ↑(f.duration x * t) ≤ s.depth (A.inc f.pt) (C.reading K z x f) := by
    rw [score, h.depth]
    exact Far.le_div
  simp only [← e]
  constructor
  · intro l ε p
    exact (C.tendsto K z x).eventually (le_mem_nhds
      ((EReal.coe_lt_coe (sub_lt_self r p)).trans_le l))
  · intro p
    by_contra! bad
    obtain ⟨t,l,u⟩ := EReal.exists_between_coe_real bad
    have w := p _ (sub_pos.mpr (EReal.coe_lt_coe_iff.mp u))
    rw [sub_sub_cancel] at w
    exact l.not_ge (ge_of_tendsto (C.tendsto K z x) w)

include esc

private theorem pole {U} {d : R₂} (hd : g.Denom U (g.op₂ d)) (x) :
    ∀ᶠ f : G.Far in γ, ∃ u : g.Rˣ, (u : g.R) = g.look x f d ∧
      s.Pole U (x/f.jump) 1 ↑(u⁻¹) := by
  apply esc
  filter_upwards [Far.eventually_out (s:={x}) isCompact_singleton U.isCompact] with f hf
  obtain ⟨w,l,r,q⟩ := h.pole hd (x/f.jump) 1
    (by rw [div_one]; exact Pattern.of_notMem (hf x rfl))
  exact ⟨⟨_,_,l,r⟩,rfl,q⟩

variable [g.GraphRules] [s.Play g.model]

/-- Eventual characterization by denominator clearing (simultaneously
for all fractions). -/
theorem reads (x : G.Z) : ∀ᶠ f : G.Far in γ, ∀ z : S,
    s.rat (C.reading K z x f) ∧ (∀ w, C.Reads K z x f w ↔ C.reading K z x f = w) := by
  obtain ⟨c⟩ := GraphRules.exists_chain (g:=g) p (.baseOn K)
  have mem : c.gen 0 ∈ (J.m K).on C.test := by
    rw [Marks.m,C.ideals]
    exact c.mem _
  have reg := GraphRules.regular (c.gate 0)
  have dense : (J.patch K).HasDense C.test :=
    ⟨_,reg,basicOpen_le_affD mem⟩
  filter_upwards [pole h esc (c.gate 0).denom x] with f hu z
  obtain ⟨u,e,w⟩ := hu
  obtain ⟨n,y,ey⟩ := Marks.meromorphic_den mem reg z
  let Dn := (c.gen 0)^n
  have E : g.look x f Dn = ↑(u ^ n) := by simp only [Dn,map_pow,Units.val_pow_eq_pow_val,e]
  let v := (↑((u ^ n)⁻¹) : g.R) * g.look x f y
  have rv : s.rat v := by
    refine s.mul.rat ?_ (h.strict _ _).rat
    rw [← inv_pow, Units.val_pow_eq_pow_val]
    exact s.rat_pow w.rat n
  have q : C.Reads K z x f v := by
    intro a b eq
    have e : y * a = Dn * b := by
      apply dense.injective
      rw [map_mul,map_mul,← ey]
      change z * ι Dn * ι a = ι Dn * ι b
      rw [← eq]
      ring
    rw [show v = _ * g.look x f y from rfl,mul_assoc,← map_mul,e,map_mul,E,
      ← mul_assoc,Units.inv_mul,one_mul]
  have unique {l} (j : C.Reads K z x f l) : l = v := by
    have eq : l * g.look x f Dn = v * g.look x f Dn := (j _ _ ey).trans (q _ _ ey).symm
    rw [E] at eq
    exact (u ^ n).isUnit.mul_left_inj.mp eq
  have eq : C.reading K z x f = v := by
    have ex : ∃ w, C.Reads K z x f w := ⟨_, q⟩
    rw [reading,dite_eq_left ex]
    exact unique ex.choose_spec
  rw [eq]
  exact ⟨rv,fun _ => ⟨fun k => (unique k).symm, fun e => e ▸ q⟩⟩

private theorem read_ord (d : R₂) (x) :
    ∀ᶠ f : G.Far in γ, C.reading K (ι d) x f = g.look x f d := by
  filter_upwards [C.reads K h esc x] with f hf
  have i := ((hf (ι d)).2 _).mpr rfl 1 d (by rw [map_one,mul_one])
  rwa [map_one,mul_one] at i

private theorem read_mul (z : S) (d : R₂) (x) : ∀ᶠ f : G.Far in γ,
    C.reading K (z * ι d) x f = C.reading K z x f * g.look x f d := by
  filter_upwards [C.reads K h esc x] with f hf
  have hz := ((hf z).2 _).mpr rfl
  exact ((hf _).2 _).mp (hz.mul C K d)

theorem depth_ord (d : R₂) (x) :
    C.depth K γ (ι d) x = (g.farProbe γ).ν x d := by
  refine tendsto_nhds_unique (C.tendsto K _ _) ((tendsto_farProbe x d).congr' ?_)
  filter_upwards [C.read_ord K h esc d x] with f e
  rw [score,e]

theorem lower {z : S} {d : R₂} {x} {r t : ℝ}
    (hr : ↑r ≤ C.depth K γ z x) (ht : ↑t ≤ C.depth K γ (ι d) x) :
    ↑(r + t) ≤ C.depth K γ (z * ι d) x := by
  rw [C.cut K h] at hr ht ⊢
  intro ε e
  filter_upwards [hr _ (half_pos e),ht _ (half_pos e),C.reads K h esc x,
    C.read_mul K h esc z d x,C.read_ord K h esc d x] with f hr ht rat mul ord
  rw [mul,← ord,show r+t-ε = r-ε/2 + (t-ε/2) by ring,mul_add,EReal.coe_add]
  exact (add_le_add hr ht).trans (s.mul.depth _ (rat _).1 (rat _).1)

variable [G.CalibrationRules]

theorem upper {z : S} {d : R₂} {U : Pattern G.Z} (cu : Continuous U.height)
    (gate : g.Denom U (g.op₂ d)) {x} {r : ℝ} (hr : ↑r ≤ C.depth K γ (z * ι d) x) :
    ↑(r - U x) ≤ C.depth K γ z x := by
  rw [C.cut K h] at hr ⊢
  intro ε e
  filter_upwards [hr _ (half_pos e),C.reads K h esc x,C.read_mul K h esc z d x,
    pole h esc gate x, ((Far.tendsto_contact cu x).mono_left esc).eventually
      (gt_mem_nhds (EReal.coe_lt_coe (lt_add_of_pos_right _ (half_pos e))))] with f hr rat mul hp l
  obtain ⟨u,hu,q⟩ := hp
  have l' := (EReal.div_le_iff_le_mul (f.dur_pos' x) (EReal.coe_ne_top _)).mp l.le
  rw [mul_comm,← EReal.coe_mul] at l'
  have p := (EReal.neg_le_neg_iff.mpr l').trans (q.depth f.pt)
  have a := (add_le_add hr p).trans (s.mul.depth _ (rat _).1 q.rat)
  rw [mul, ← hu, mul_assoc, Units.mul_inv, mul_one, ← EReal.coe_neg, ← EReal.coe_add] at a
  convert a using 2
  ring

theorem meromorphic (e : g.Horizon γ) :
    J.Meromorphic C.test K (C.depth K γ) where
  integr d x := by
    change _ ≤ C.depth K γ (ι d) x
    rw [C.depth_ord K h esc,EReal.coe_zero]
    exact (h.graph_reads esc e).nonneg ..
  ord {a d} ca := by
    have eq : C.depth K γ (ι d) = ((g.farProbe γ).ν · d) :=
      funext (C.depth_ord K h esc d)
    change _ ↔ DepthMargin _ _ (C.depth K γ (ι d))
    rw [eq,C.ideals,(h.graph_reads esc e).mem,DepthProbe.pass_iff _ ca]
  lower _ := C.lower K h esc
  upper {a c} env := by
    obtain ⟨u⟩ := GraphRules.exists_chain (g:=g) p a
    obtain ⟨n,m⟩ := u.cofinal _ env
    rw [C.ideals]
    refine ⟨_,u.mem n, fun z x _ hz => ?_⟩
    exact (EReal.coe_le_coe (sub_le_sub_left (m.le.2 x) _)).trans
      (C.upper K h esc (u.gate n).outer.cutoff.continuous (u.gate n).denom hz)

end SquareChart
end Game
end OAI.NumberTheory.Langlands.FundamentalCurve

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Game.CurveRules

open Ground Context TopologicalSpace

variable {k : Type} [Field k] {G : Ground} {g : Game G k}
variable {A : Arena G} {s : Scores A g.R}
variable [ContinuousConstSMul G.Z G.Pt]

abbrev doubleSquare (z : g.CurveRules s) (p) : g.SquareChart p (g.double p) :=
  ⟨(g.origin (two G.Z p)).2,z.double_on p⟩

abbrev planeSquare (z : g.CurveRules s) (res sep) : g.SquareChart ⊥ (g.plane res sep) :=
  ⟨(g.board res sep (free G.Z 2)).2,z.plane_board res sep⟩

variable [s.Play g.model] [g.GraphRules] [G.Places] [G.CalibrationRules]
variable {γ : Ultrafilter G.Far}

theorem double_tests (z : g.CurveRules s) (h : g.OperatorRules s)
    (esc : γ.toFilter ≤ Far.escape G) (e : g.Horizon γ)
    (p K) :
    (g.double p).Tests (g.origin _) K ((z.doubleSquare p).depth K γ) :=
  ((z.doubleSquare p).meromorphic K h esc e).tests (z.double p).toLaw (z.double_chart p)
    (fun _ _ i => i.generatedAt_frac ((z.double_chart p).regular.hasDense _))

theorem plane_tests (z : g.CurveRules s) (h : g.OperatorRules s)
    (esc : γ.toFilter ≤ Far.escape G) (e : g.Horizon γ)
    (res sep K) :
    (g.plane res sep).Tests (g.board res sep (free G.Z 2)) K
      ((z.planeSquare res sep).depth K γ) :=
  ((z.planeSquare res sep).meromorphic K h esc e).tests
    (z.laws _ _).binary.toLaw (z.plane_chart _ _)
    (fun _ _ i => i.generatedAt_frac ((z.plane_chart _ _).regular.hasDense _))

end OAI.NumberTheory.Langlands.FundamentalCurve.Game.CurveRules
