module

public import OAI.NumberTheory.BSD.C05.Grid.Sect.API
import OAI.NumberTheory.BSD.C05.Grid.Sect.Window
import OAI.NumberTheory.BSD.Cat.Exact

noncomputable section
open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage Function Filter Topology

namespace OAI.NumberTheory.BSD.C05.Tower

variable {ι : Bool → Type} [∀ i, Finite (ι i)]
variable {f g p : DFace ι}
variable {M : MarkAlg} {C : Stage} {k : C.Scalars Kalg} {m : ℝ}

namespace Window

variable (w : Window f)

/-! ## Window test -/

abbrev Has.pc {w : Window f} (h : w.Has g) : PCFace ι := ⟨g, h.tiny⟩
abbrev src (a : w.Col) : PCFace ι := a.property.has.pc

open Classical in
@[instance_reducible] def test : DTest ι where
  Col := w.Col
  Row := {ab : w.Col × w.Col // ab.1 < ab.2}
  src := w.src
  tgt r := w.src r.val.2
  mat r c := if c = r.val.1 then 1 else if c = r.val.2 then -1 else 0
  incidence {r c} h := by
    split at h
    · subst c; exact r.property.le
    split at h
    · subst c; exact le_rfl
    · contradiction

variable (d : GDiag M ι C) (W : DWidth ι)

theorem eqn (x : w.test.dom d W) (a b : w.Col) (h : a < b) :
    w.test.eqn d W x ⟨(a,b), h⟩ =
      d.res (show w.src a ≤ w.src b from h.le) W (x a) - x b := by
  classical
  let r : w.test.Row := ⟨(a,b), h⟩
  have h1 : w.test.mat r a = 1 := ite_eq_left rfl
  have h2 : w.test.mat r b = -1 := (ite_eq_right h.ne').trans (ite_eq_left rfl)
  let := Fintype.ofFinite w.test.Col
  have F (c : w.test.Col) :
      w.test.entry d W r c (x c) =
        (if c = a then d.res (show w.src a ≤ w.src b from h.le) W (x a) else 0)
        - if c = b then x b else 0 := by
    by_cases hca : c = a
    · subst c
      have hab : w.test.src a ≤ w.test.tgt r := h.le
      rw [w.test.entry_apply d W hab, h1, one_smul, ite_eq_left rfl, ite_eq_right h.ne, sub_zero]
    by_cases hcb : c = b
    · subst c
      have hbb : w.test.src b ≤ w.test.tgt r := le_rfl
      rw [w.test.entry_apply d W hbb, h2, neg_one_smul, ite_eq_right hca, ite_eq_left rfl, zero_sub]
      rw [d.res_refl]
      rfl
    have hz : w.test.mat r c = 0 := (ite_eq_right hca).trans (ite_eq_right hcb)
    rw [ite_eq_right hca, ite_eq_right hcb, sub_zero, w.test.entry_of_zero d W hz]
    rfl
  rw [DTest.eqn_apply, Finset.sum_congr rfl (fun c _ => F c), Finset.sum_sub_distrib]
  simp

def proj (a : w.Col) : w.test.obj d W ⟶ₒ d.cell (w.src a) W :=
  w.test.proj d W a

theorem comm_proj (a b : w.Col) (h : a ≤ b) :
    d.res (show w.src a ≤ w.src b from h) W ∘ₒ w.proj d W a = w.proj d W b := by
  rcases h.eq_or_lt with rfl | h
  · simp
  ext x
  have he := congrFun (w.test.solve x) ⟨(a,b), h⟩
  rw [eqn] at he
  exact sub_eq_zero.mp he

/-- Evaluation anywhere in the window, via inflation. -/
def ev (hg : w.Has g) : w.test.obj d W ⟶ₒ d.cell hg.pc W :=
  let a : w.Col := ⟨_,hg.inflate⟩
  d.res (show w.src a ≤ hg.pc from hg.inflate_le) W ∘ₒ w.proj d W a

theorem ev_proj (a : w.Col) (hg : w.Has g) (h : a.val ≤ g) :
    w.ev d W hg =
      d.res (show w.src a ≤ hg.pc from h) W ∘ₒ w.proj d W a := by
  let b : w.Col := ⟨_,hg.inflate⟩
  have he : a.val = w.inflate a.val :=
    a.property.ext a.property.has.inflate (w.support_inflate _).symm
  have hab : a ≤ b := he.trans_le (w.inflate_mono h)
  rw [d.res_trans (show w.src a ≤ w.src b from hab) hg.inflate_le,
      Obj.Hom.assoc, w.comm_proj d W a b hab]
  rfl

theorem ev_col (a : w.Col) : w.ev d W a.property.has = w.proj d W a := by
  rw [w.ev_proj d W a a.property.has le_rfl, Rep.res_refl]
  rfl

theorem comm (hg : w.Has g) (hp : w.Has p) (h : g ≤ p) :
    d.res (show hg.pc ≤ hp.pc from h) W ∘ₒ w.ev d W hg = w.ev d W hp := by
  let a : w.Col := ⟨_,hg.inflate⟩
  rw [w.ev_proj d W a hg hg.inflate_le, w.ev_proj d W a hp (hg.inflate_le.trans h),
    ← Obj.Hom.assoc, ← Rep.res_trans]

variable {d W}

theorem comm_apply (hg : w.Has g) (hp : w.Has p) (h : g ≤ p) (x : w.test.obj d W) :
    d.res (show hg.pc ≤ hp.pc from h) W (w.ev d W hg x) = w.ev d W hp x :=
  DFunLike.congr_fun (w.comm d W hg hp h) x

theorem lift {X : C.Obj} (t : ∀ g (hg : w.Has g), X ⟶ₒ d.cell hg.pc W)
    (ht : ∀ {g p} (hg : w.Has g) (hp : w.Has p) (h : g ≤ p),
      d.res (show hg.pc ≤ hp.pc from h) W ∘ₒ t g hg = t p hp) :
    ∃ b : X ⟶ₒ w.test.obj d W, ∀ g hg, w.ev d W hg ∘ₒ b = t g hg := by
  let tx : X ⟶ₒ w.test.dom d W := Obj.Hom.pi fun a => t _ a.property.has
  have solve (x) : w.test.eqn d W (tx x) = 0 := by
    funext ⟨⟨a,b⟩,h⟩
    rw [eqn]
    exact sub_eq_zero.mpr (DFunLike.congr_fun
      (ht a.property.has b.property.has h.le) x)
  refine ⟨w.test.lift tx solve, fun g hg => ?_⟩
  exact ht hg.inflate.has hg hg.inflate_le

theorem of_larger (d : GDiag M ι C) (W : DWidth ι) (v : Window f) (h : w.Has ≤ v.Has) :
    ∃ b : v.test.obj d W ⟶ₒ w.test.obj d W,
      ∀ g hg, w.ev d W hg ∘ₒ b = v.ev d W (h g hg) :=
  w.lift _ fun hg hp he => v.comm d W (h _ hg) (h _ hp) he

theorem of_compatible {X : C.Obj} {t : ∀ p : PCFace ι, f ≤ p.val → (X ⟶ₒ d.cell p W)}
    (ht : d.Compatible t) :
    ∃ b : X ⟶ₒ w.test.obj d W,
      ∀ g (hg : w.Has g), w.ev d W hg ∘ₒ b = t hg.pc hg.le :=
  w.lift _ fun hg hp h => ht hg.le (show hg.pc ≤ hp.pc from h)

variable [C.Full]

/-- Evaluation injective at a large point. -/
theorem injective (hd : d.Grid k m) (hw : w.Deep W)
    (hp : w.Has p) (hl : f.Large W p) :
    Injective (w.ev d W hp) := by
  intro x y e
  let P g := ∀ hg : w.Has g, w.ev d W hg x = w.ev d W hg y
  have s : w.Spread W P := by
    constructor
    · intro g q hg hq h hP _
      rw [← w.comm_apply hg hq h, ← w.comm_apply hg hq h, hP hg]
    · intro g q u t hg hq hc hz hP _
      apply hd.res_injective_of_cut hg.pc hq.pc hc hz
      rw [w.comm_apply hg hq hc.le, w.comm_apply hg hq hc.le, hP hq]
  apply w.test.proj_ext
  intro a
  have he := s.all hw hp hl (fun _ => e) a.property.has a.property.has
  rw [ev_col] at he
  exact he

/-- Budget gives the same bound for test volume via the two estimates. -/
theorem bound (hd : d.Grid k m) {n r} (hb : w.Budget n W r) :
    w.test.vol d W ≤ m * r := by
  rcases hb with ⟨hw,p,hp,hl,hle⟩ | ⟨_,ht⟩
  · refine (Obj.Hom.vol_le_of_injective (w.injective hd hw hp hl)).trans ?_
    rw [hd.vol, hl.point.cap]
    exact mul_le_mul_of_nonneg_left hle hd.nonneg
  · let := Fintype.ofFinite w.test.Col
    refine (w.test.vol_le_sum d W).trans ?_
    simp only [hd.vol, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left ht hd.nonneg

end Window

variable {d : GDiag M ι C} [C.Full] {W : DWidth ι}

/-! ## Window limit -/

/-- A tail suitable for computing the volume, with anchor p. -/
structure Run (d : GDiag M ι C) (W : DWidth ι) (f : DFace ι) where
  w : ℕ → Window f
  mono : Monotone (fun n => (w n).Has)
  exhaust {g : DFace ι} : g.Tiny → f ≤ g → ∀ᶠ n in atTop, (w n).Has g
  p : PCFace ι
  anchor (n) : (w n).Has p.val
  inj (n) : Injective ((w n).ev d W (anchor n))

namespace Run

variable (r : Run d W f)

omit [C.Full] in
theorem le : f ≤ r.p.val := (r.anchor 0).le

abbrev mark (n) : (r.w n).test.obj d W ⟶ₒ d.cell r.p W :=
  (r.w n).ev d W (r.anchor n)

/-- The intersection cut. -/
def cut : (d.cell r.p W).Cut := ⨅ n, (r.mark n).range

omit [C.Full] in
theorem anti : Antitone (fun n => (r.mark n).range) := by
  intro i j hij
  obtain ⟨a, ha⟩ := (r.w i).of_larger d W _ (r.mono hij)
  have hm : r.mark i ∘ₒ a = r.mark j := ha _ (r.anchor i)
  dsimp only
  rw [← hm, Obj.Hom.range_comp]
  exact Obj.Hom.map_le_range _ _

theorem tends :
    Tendsto (fun n => (r.w n).test.vol d W) atTop (𝓝 r.cut.sub.vol) := by
  rw [Obj.Cut.vol_sub]
  refine ((HeckeWeil.AR.continuous_len.tendsto _).comp (tendsto_atTop_iInf r.anti)).congr ?_
  exact fun n => Obj.Hom.len_map_of_injective (r.inj n) ⊤

omit [C.Full] in
theorem leg_injective (c : d.SectCone f W) : Injective (c.leg r.p r.le) := by
  intro x y e
  refine c.joint fun g h => ?_
  obtain ⟨n, hg⟩ := (r.exhaust g.property h).exists
  obtain ⟨a, ha⟩ := (r.w n).of_compatible c.compat
  have happ (p : PCFace ι) (hp : (r.w n).Has p.val) (z) :
      (r.w n).ev d W hp (a z) = c.leg p hp.le z :=
    DFunLike.congr_fun (ha _ hp) z
  have ex : a x = a y := r.inj n (((happ r.p (r.anchor n) x).trans e).trans
    (happ r.p (r.anchor n) y).symm)
  rw [← happ g hg, ← happ g hg, ex]

theorem exists_partial (n) :
    ∃ b : r.cut.sub ⟶ₒ (r.w n).test.obj d W, r.mark n ∘ₒ b = r.cut.incl := by
  let e := (r.mark n).subIso (r.inj n) rfl
  have h : r.cut.incl.range ≤ (r.mark n).range :=
    r.cut.range_incl.trans_le (iInf_le _ n)
  refine ⟨e.symm.hom ∘ₒ r.cut.incl.restrict _ h, Obj.Hom.ext fun z => ?_⟩
  exact congrArg (r.mark n).range.incl (e.apply_symm_apply (r.cut.incl.restrict _ h z))

section

variable {r}
variable (b : ∀ n, r.cut.sub ⟶ₒ (r.w n).test.obj d W)
variable (hb : ∀ n, r.mark n ∘ₒ b n = r.cut.incl)
include hb

theorem stable {i j : ℕ} (hij : i ≤ j) (hg : (r.w i).Has g) :
    (r.w i).ev d W hg ∘ₒ b i = (r.w j).ev d W (r.mono hij g hg) ∘ₒ b j := by
  obtain ⟨a, ha⟩ := (r.w i).of_larger d W _ (r.mono hij)
  have he : b i = a ∘ₒ b j := by
    apply (Obj.Hom.cancel_left (r.inj i)).mp
    rw [← Obj.Hom.assoc, ha]
    exact (hb i).trans (hb j).symm
  rw [he, ← Obj.Hom.assoc, ha]

theorem exists_leg (g : PCFace ι) (h : f ≤ g.val) :
    ∃ a : r.cut.sub ⟶ₒ d.cell g W, ∀ n (hg : (r.w n).Has g.val),
      (r.w n).ev d W hg ∘ₒ b n = a := by
  obtain ⟨i, hi⟩ := (r.exhaust g.property h).exists
  refine ⟨(r.w i).ev d W hi ∘ₒ b i, fun j hj => ?_⟩
  rcases le_total j i with h | h
  · exact stable b hb h hj
  · exact (stable b hb h hi).symm

theorem factors {X : C.Obj} {t : ∀ g : PCFace ι, f ≤ g.val → (X ⟶ₒ d.cell g W)}
    (ht : d.Compatible t) :
    ∃ a : X ⟶ₒ r.cut.sub, ∀ n (g : PCFace ι) (hg : (r.w n).Has g.val),
      (r.w n).ev d W hg ∘ₒ b n ∘ₒ a = t g hg.le := by
  choose v hv using fun n => (r.w n).of_compatible ht
  have hm (n) : r.mark n ∘ₒ v n = t r.p r.le := hv n _ (r.anchor n)
  have h : (t r.p r.le).range ≤ r.cut := by
    refine le_iInf fun n => ?_
    rw [← hm n, Obj.Hom.range_comp]
    exact Obj.Hom.map_le_range _ _
  let a := (t r.p r.le).restrict _ h
  refine ⟨a, fun n g hg => ?_⟩
  have he : b n ∘ₒ a = v n := by
    apply (Obj.Hom.cancel_left (r.inj n)).mp
    change r.mark n ∘ₒ _ = r.mark n ∘ₒ _
    rw [← Obj.Hom.assoc, hb, hm]
    rfl
  rw [he]
  exact hv n _ hg

end

/-- Representation by the intersection cut. -/
theorem limit :
    ∃ c : d.SectCone f W, c.IsLimit ∧
      Tendsto (fun n => (r.w n).test.vol d W) atTop (𝓝 c.obj.vol) := by
  choose b hb using r.exists_partial
  choose a ha using exists_leg b hb
  have hm : a r.p r.le = r.cut.incl :=
    (ha r.p r.le 0 (r.anchor 0)).symm.trans (hb 0)
  have hc : d.Compatible a := by
    intro g p h k
    obtain ⟨n, hg, hp⟩ := ((r.exhaust g.property h).and
      (r.exhaust p.property (h.trans k))).exists
    rw [← ha g h n hg, ← ha p (h.trans k) n hp,
      ← Obj.Hom.assoc, Window.comm _ d W hg hp k]
  refine ⟨⟨r.cut.sub, a, hc, fun h => r.cut.incl_injective (by rw [← hm]; exact h ..)⟩,
    ?_, r.tends⟩
  intro X t ht
  obtain ⟨v, hv⟩ := factors b hb ht
  refine ⟨v, fun g h => ?_⟩
  change a g h ∘ₒ v = _
  obtain ⟨n, hg⟩ := (r.exhaust g.property h).exists
  rw [← ha g h n hg, Obj.Hom.assoc, hv n g hg]

end Run

/-! ## Construct the tower -/

namespace Nest

variable (z : Nest f) (hd : d.Grid k m)

theorem inside {n : ℕ} (h : ‖W‖ ≤ n) :
    (z.w n).Deep W ∧ ∃ p, (z.w n).Has p ∧ f.Large W p := by
  obtain ⟨hw,p,hp,hl,_⟩ | ⟨hn,_⟩ := z.budget n W
  · exact ⟨hw,p,hp,hl⟩
  · exact (hn.not_ge h).elim

include z hd

theorem at_anchor (hl : f.Large W p) :
    Injective (d.seval ⟨p, hl.point.tiny⟩ hl.le W) ∧
    ∃ c : d.SectCone f W, c.IsLimit ∧
      Tendsto (fun n => (z.w n).test.vol d W) atTop (𝓝 c.obj.vol) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((z.exhaust hl.point.tiny hl.le).and
      (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ‖W‖)))
  let r : Run d W f := {
    w n := z.w (n+N)
    mono _ _ h := z.mono (Nat.add_le_add_right h N)
    exhaust ht h := (tendsto_add_atTop_nat N).eventually (z.exhaust ht h)
    p := ⟨p, hl.point.tiny⟩
    anchor n := (hN _ (Nat.le_add_left N n)).1
    inj n := (z.w (n+N)).injective hd
      (z.inside (hN _ (Nat.le_add_left N n)).2).1 _ hl }
  obtain ⟨c, hc, ht⟩ := r.limit
  exact ⟨r.leg_injective (d.sectCone f W), c, hc, (tendsto_add_atTop_iff_nat N).mp ht⟩

theorem exists_limit (W) :
    ∃ c : d.SectCone f W, c.IsLimit ∧
      Tendsto (fun n => (z.w n).test.vol d W) atTop (𝓝 c.obj.vol) := by
  obtain ⟨p, hl⟩ := f.exists_large W
  exact (z.at_anchor hd hl).2

theorem le_test {n : ℕ} (h : ‖W‖ ≤ n) : d.vol f W ≤ (z.w n).test.vol d W := by
  obtain ⟨p, hp, hl⟩ := (z.inside h).2
  obtain ⟨a, ha⟩ := (z.w n).of_compatible (d.sectCone f W).compat
  refine Obj.Hom.vol_le_of_injective (f := a) (fun x y hxy => (z.at_anchor hd hl).1 ?_)
  have e : (z.w n).ev d W hp ∘ₒ a = d.seval hp.pc hp.le W := ha p hp
  exact ((DFunLike.congr_fun e x).symm.trans (congrArg ((z.w n).ev d W hp) hxy)).trans
    (DFunLike.congr_fun e y)

end Nest

theorem has (hd : d.Grid k m) : d.HasSections := by
  intro f W
  obtain ⟨z⟩ := exists_nest f
  obtain ⟨c, hc, _⟩ := z.exists_limit hd W
  exact ⟨c,hc⟩

def Nest.tower (z : Nest f) : SectionTower f where
  test n := (z.w n).test
  c := z.c
  c_pos := z.pos
  deg := z.d
  tendsto_vol hd W := by
    obtain ⟨c, hc, ht⟩ := z.exists_limit hd W
    rwa [hc.vol_eq (has hd)]
  le_test hd _ _ h := z.le_test hd h
  bound hd n W := (z.w n).bound hd (z.budget n W)

end OAI.NumberTheory.BSD.C05.Tower

namespace OAI.NumberTheory.BSD.C05

public theorem sectionAPI : SectionAPI where
  has := Tower.has
  eval hd f _ _ hp := ((Tower.exists_nest f).some.at_anchor hd hp).1
  exists_tower f := ⟨(Tower.exists_nest f).some.tower⟩

end OAI.NumberTheory.BSD.C05
