module
public import OAI.NumberTheory.BSD.RADCOM.C02.Stamp.Relay
public import OAI.NumberTheory.HeckeWeil.T.ScoreAPI
public import OAI.NumberTheory.HeckeWeil.T.WidthAPI
import OAI.NumberTheory.BSD.RADCOM.C02.Stamp.Slice.Copy

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Stamp.Slice

open Filter
open OAI.NumberTheory.ExtendedRiemannHypothesis (View soft)
open OAI.NumberTheory.HeckeWeil.T
open OAI.NumberTheory.BSD.RADCOM.Layout
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open scoped Topology Classical

variable {K : Type} [Field K] {I : Type 1}
  {τ : Type} {D : Decor τ} {L : Layout τ}

structure Stage (K : Type) (D : Decor τ) (L : Layout τ) where
  g : Card K D L
  sites : Finset Plane
  part : Bool → Matrix (D.Let L) g.X K

namespace Stage

variable (s : Stage K D L)

structure Good : Prop where
  zero : 0 ∈ s.sites
  split : s.g.Split s.sites (s.part true) (s.part false)

def label (x : s.g.X) : Bool :=
  decide (∃ r y, s.part true r y ≠ 0 ∧ s.g.view.rel 0 y x)

def wt (x : s.g.X) := (s.label x).toNat

lemma has : s.g.view.Has 0 s.label := by
  intro x y h
  unfold label
  simp only [decide_eq_decide]
  constructor
  · rintro ⟨r,z,ne,hz⟩
    exact ⟨r,z,ne,s.g.view.trans hz h⟩
  · rintro ⟨r,z,ne,hz⟩
    exact ⟨r,z,ne,s.g.view.trans hz (s.g.view.symm h)⟩

variable {s}

lemma Good.label_eq (h : s.Good) {b r x} (ne : s.part b r x ≠ 0) :
    s.label x = b := by
  cases b
  · refine decide_eq_false ?_
    rintro ⟨a,y,ne',rel⟩
    exact h.split.disjoint 0 h.zero a r y x ne' ne rel
  · exact decide_eq_true ⟨r,x,ne,s.g.view.refl ..⟩

lemma Good.value (h : s.Good) (r x) :
    s.g.T r x = s.part (s.label x) r x := by
  have zero (b) (hb : s.label x ≠ b) : s.part b r x = 0 :=
    not_ne_iff.mp fun ne => hb (h.label_eq ne)
  rw [h.split.total, Matrix.add_apply]
  cases e : s.label x
  · rw [zero true (by simp [e]), zero_add]
  · rw [zero false (by simp [e]), add_zero]

lemma Good.unique (h : s.Good) {p} (hp : p ∈ s.sites) {b c r t x y}
    (nx : s.part b r x ≠ 0) (ny : s.part c t y ≠ 0)
    (rel : s.g.view.rel p x y) : b = c := by
  cases b <;> cases c
  · rfl
  · exact (h.split.disjoint p hp t r y x ny nx (s.g.view.symm rel)).elim
  · exact (h.split.disjoint p hp r t x y nx ny rel).elim
  · rfl

/-! ## Arrays -/

variable (s) {n : ℕ}

abbrev rep (L : Layout τ) (n : ℕ) := Layout.join (fun _ : Fin n => L)

abbrev many (n : ℕ) : Card K D (rep L n) :=
  D.pi (fun _ => s.g)

def weight (x : Fin n → s.g.X) := ∑ j, s.wt (x j)

abbrev layer (n k : ℕ) : Card K D (rep L n) :=
  (s.many n).slice s.weight k

lemma cut [ScoreAPI] {C : Tariff K} (na : ¬C.arch) (n k : ℕ) :
    Gen.Cheaper C (s.layer n k) (s.many n) 0 := by
  apply cheaper_slice na
  intro x y h
  exact Finset.sum_congr rfl fun j _ => congrArg Bool.toNat (s.has (h j))

lemma high (n k : ℕ) (h : n < k) : (s.layer n k).T = 0 := by
  ext r x
  let c := count (fun j => s.label (x j))
  exact ite_eq_right (ne_of_lt ((Nat.le_of_lt_succ c.isLt).trans_lt h))

abbrev branch (b : Bool) := s.g.set (s.part b)
abbrev base (k : Fin (n+1)) := D.pi (fun j => s.branch ((model k).val j))
abbrev sign (k : Fin (n+1)) := Gen.banner K (Words k) s.sites
abbrev sorted (k : Fin (n+1)) := (s.sign k).attach (s.base k)

def unsort (L : Layout τ) {k : Fin (n+1)} (b : Words k) :
    Hom (rep L n) (rep L n) where
  e := {
    toFun := fun p => ⟨(sort b).symm p.1,p.2⟩
    invFun := fun p => ⟨sort b p.1,p.2⟩
    left_inv := by intro p; simp
    right_inv := by intro p; simp }
  tag_map _ := rfl

def turn (k : Fin (n+1)) (x : (s.sorted k).X) := unsort L x.1
abbrev back (k : Fin (n+1)) := D.twirl (s.sorted k) (s.turn k)

lemma tag (k : Fin (n+1)) {p} (hp : p ∈ s.sites) :
    (s.sorted k).view.Has p (s.turn k) :=
  fun _ _ rel => congrArg (unsort L) (rel.1 (Finset.mem_insert_of_mem hp))

abbrev row (r : D.Let (rep L n)) (j : Fin n) : D.Let L :=
  fun t => r ⟨j,t⟩

lemma back_T {k : Fin (n+1)} (r : D.Let (rep L n))
    (b : Words k) (x : Fin n → s.g.X) :
    (s.back k).T r (b,x) = ∏ j, s.part (b.val j) (row r j) (x (sort b j)) := by
  change 1 * (∏ j, s.part ((model k).val j)
      (row (((unsort L b).relabel D.alpha).symm r) j) (x j)) = _
  rw [one_mul, ← Hom.relabel_symm]
  symm
  refine Fintype.prod_equiv (sort b) _ _ fun j => ?_
  rw [key]
  change _ = s.part (b.val j) (row r ((sort b).symm (sort b j))) _
  rw [(sort b).symm_apply_apply]

/-! ## Recoding -/

structure Frame (k : Fin (n+1)) where
  b : Words k
  x : Fin n → s.g.X
  live : ∀ j, ∃ r, s.part (b.val j) r (x j) ≠ 0

variable {s} {k : Fin (n+1)}

def Frame.y (i : s.Frame k) : Fin n → s.g.X :=
  fun j => i.x ((sort i.b).symm j)

lemma Frame.y_sort (i : s.Frame k) (j) : i.y (sort i.b j) = i.x j := by
  simp [Frame.y]

lemma Good.rel (h : s.Good) (p : Plane) (i i' : s.Frame k) :
    (∀ j, s.g.view.rel p (i.x j) (i'.x j)) ↔
      ((p ∈ insert 0 s.sites → i.b = i'.b) ∧
        ∀ j, s.g.view.rel p (i.y j) (i'.y j)) := by
  rw [Finset.insert_eq_of_mem h.zero]
  by_cases hp : p ∈ s.sites
  · constructor
    · intro left
      have eq : i.b = i'.b := by
        refine Subtype.ext <| funext fun j => ?_
        obtain ⟨r,hr⟩ := i.live j
        obtain ⟨t,ht⟩ := i'.live j
        exact h.unique hp hr ht (left j)
      refine ⟨fun _ => eq, fun j => ?_⟩
      unfold Frame.y
      rw [eq]
      exact left _
    · rintro ⟨hb,rel⟩ j
      rw [← i.y_sort, ← i'.y_sort, hb hp]
      exact rel _
  · have triv := s.g.view.rel_of_notMem (fun he => hp (h.split.supp he))
    simp [hp, triv]

lemma Good.same [ScoreAPI] (h : s.Good) (k : Fin (n+1)) :
    Same (s.layer n k) (s.back k) := by
  refine recode (fun i : s.Frame k => i.x) (fun i => (i.b,i.y))
    ?_ ?_ (fun p i i' => h.rel p i i') ?_ ?_
  · intro r x ne
    change (if s.weight x = k then ∏ j, s.g.T (row r j) (x j) else 0) ≠ 0 at ne
    split at ne
    · rename_i w
      refine ⟨⟨⟨fun j => s.label (x j), Fin.ext w⟩, x, fun j => ⟨row r j, ?_⟩⟩,rfl⟩
      have nj := Finset.prod_ne_zero_iff.mp ne j (Finset.mem_univ j)
      rw [h.value] at nj
      exact nj
    · contradiction
  · rintro r ⟨b,y⟩ ne
    rw [back_T] at ne
    refine ⟨⟨b, fun j => y (sort b j), fun j => ⟨row r j,
      Finset.prod_ne_zero_iff.mp ne j (Finset.mem_univ j)⟩⟩,?_⟩
    exact Prod.ext rfl (funext fun j => congrArg y ((sort b).apply_symm_apply j))
  · intro i
    change (∑ j, s.g.s (i.x j)) = 0 + ∑ j, s.g.s (i.y j)
    rw [zero_add]
    exact Fintype.sum_equiv (sort i.b) _ _ (fun j => by rw [i.y_sort])
  · intro r i
    refine Eq.trans ?_ (s.back_T r i.b i.y).symm
    have label (j) : s.label (i.x j) = i.b.val j :=
      h.label_eq (i.live j).choose_spec
    have w : s.weight i.x = k := by
      simpa only [weight, wt, label, count] using congrArg Fin.val i.b.property
    change (if s.weight i.x = k then ∏ j, s.g.T (row r j) (i.x j) else 0) = _
    simp only [ite_eq_left w, h.value, label, i.y_sort]

end Stage

/-! ## Direct sum price -/

variable [CharZero K] {S : Setup K I} {s : Spec S} {F : Hand s D} {J w : ℝ}
variable [ScoreAPI] [WidthAPI]

lemma direct_stage (relay : F.Relay J) (picker : F.Picker) (t : I → Stage K D L)
    (cg : Caged S.u (fun i => (t i).g))
    (good : ∀ᶠ i in S.u, (t i).Good ∧ D.spot J ∈ (t i).sites)
    (wid : Tendsto (fun i => width (t i).sites) S.u (𝓝 w)) :
    F.val (fun i => (t i).g) = Money.lse w
      (fun b => F.val (fun i => (t i).branch b)) := by
  have bound : ∀ᶠ i in S.u, ∀ p ∈ (t i).sites, ‖p‖ ≤ w+1 := by
    filter_upwards [good,wid.eventually_le_const (lt_add_one w)] with i hi h p hp
    rw [← dist_zero_right, ← width_pair]
    exact (width_mono (Finset.insert_subset hp (Finset.singleton_subset_iff.mpr hi.1.zero))).trans h
  have cm (n) : Caged S.u (fun i => (t i).many n) :=
    Caged.pi (g := fun _ i => (t i).g) fun _ => cg
  have cl (n k) : Caged S.u (fun i => (t i).layer n k) := cm n
  have cb (b) : Caged S.u (fun i => (t i).branch b) := cg
  have layer (n) (k : Fin (n+1)) : F.val (fun i => (t i).layer n k)
      = rate w (fun b => F.val (fun i => (t i).branch b)) k := by
    have := exists_word k
    have cz : Caged S.u (fun i => (t i).sign k) := caged_banner bound
    have cf : Caged S.u (fun i => (t i).base k) := cm n
    have cs : Caged S.u (fun i => (t i).sorted k) := cz.prod cf
    have cr : Caged S.u (fun i => (t i).back k) := cs
    refine (val_eq F (cl n k) cr (good.mono fun i hi => hi.1.same k)).trans ?_
    refine (relay cs (fun i => (t i).turn k) (good.mono fun i hi =>
      ⟨(t i).tag k hi.1.zero,(t i).tag k hi.2⟩)).trans ((F.val_attach cz cf).trans ?_)
    unfold rate
    rw [add_comm]
    refine congrArg₂ (· + ·) (F.val_pi (fun j => cb ((model k).val j))) ?_
    refine (s.ask_banner (R := fun _ => Words k) _).trans ?_
    congr 1
    unfold Spec.mkMoney
    apply Money.mk_cast.mpr
    refine Tendsto.mul_const _ ?_
    have ht : Tendsto (Sigma.fst : S.Pair → I) s.u S.u := by
      rw [← s.map]; exact le_rfl
    apply (wid.comp ht).congr'
    filter_upwards [s.eventually_fst.mpr good] with i hi
    rw [Finset.insert_eq_of_mem hi.1.zero]; rfl
  apply rate_eq (ge_of_tendsto' wid fun _ => width_nonneg _)
  · intro n k
    rw [← layer]
    refine (F.cheaper_zero (cl n k) (cm n)
      (Eventually.of_forall fun i => (t i).cut (S.na i) n k)).trans_eq ?_
    simpa using F.val_pi (fun _ : Fin n => cg)
  · intro hx ε he
    have wt (i x) : (t i).wt x ≤ 1 := by
      unfold Stage.wt; cases (t i).label x <;> decide
    obtain ⟨n,hn,k,hk⟩ := picker cg ((F.ne_bot cg).mp hx)
      (fun i => (t i).wt) ⟨1,wt⟩ ε he
    refine ⟨n,hn,?_⟩
    by_cases h : n < k
    · refine ⟨0,hk.trans (add_le_add ?_ le_rfl)⟩
      have zero : F.val (fun i => (t i).layer n k) = ⊥ := by
        by_contra ne
        obtain ⟨i,hi⟩ := ((F.ne_bot (cl n k)).mp ne).exists
        exact hi ((t i).high n k h)
      exact zero.le.trans bot_le
    · refine ⟨⟨k,by omega⟩,?_⟩
      rw [← layer]
      exact hk

theorem direct {a : ℝ} (ha : 0 < a) (h : a ≤ J)
    (relay : F.Relay a) (picker : F.Picker) : F.Direct J := by
  intro L g A B sites w cg good wid
  let t (i) : Stage K D L := ⟨g i, sites i, fun b => if b then A i else B i⟩
  refine (direct_stage (relay_up F ha h relay) picker t cg
    (good.mono fun i hi => ⟨⟨hi.1,hi.2.2⟩,hi.2.1⟩) wid).trans ?_
  congr 1
  funext b
  cases b <;> rfl

end OAI.NumberTheory.BSD.RADCOM.Stamp.Slice

namespace OAI.NumberTheory.BSD.RADCOM.Stamp

public theorem sliceAPI [OAI.NumberTheory.HeckeWeil.T.ScoreAPI] [OAI.NumberTheory.HeckeWeil.T.WidthAPI] : SliceAPI where
  direct := fun ha h relay picker => Slice.direct ha h relay picker
  picker := fun raw => Slice.picker raw

end OAI.NumberTheory.BSD.RADCOM.Stamp
