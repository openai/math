module
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Basic
import OAI.NumberTheory.BSD.RADCOM.C09.Chart.Basic
public import OAI.NumberTheory.BSD.RADCOM.C11.Tree.HiddenEI
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.TransferEI
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.ProductSystem
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.PDBound
public import OAI.NumberTheory.BSD.RADCOM.C05.EI.Services
import OAI.NumberTheory.BSD.RADCOM.C11.World.TestPD

/-!
# EI survives nested tight splittings

Make one chain in the root from the tree of tight splittings.
Its layers are order-isomorphic (with lengths and degrees)
to lattices of the leaves.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11.HiddenEI

open Energy Sheet OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness

variable {b : Blocks} {v : Dims b}
variable {C : Sheet} [C.Length] [C.Complete] {S : Shell C}
  {c : Chart S (Form v)}

variable {L M N : Type*} [RankLat L] [RankLat M] [RankLat N]
variable {d : Deg L (Form v)} {e : Deg M (Form v)} {h : Deg N (Form v)}

/-- Identify the source degree lattice with an interval of the target. -/
structure Bind (d : Deg L (Form v)) (e : Deg M (Form v)) where
  f : L → M
  le {x y} : f x ≤ f y ↔ x ≤ y
  ran {z} : f ⊥ ≤ z → z ≤ f ⊤ → z ∈ Set.range f
  len_eq (x) : len (f x) = len x + len (f ⊥)
  reg (x) : e.Reg (f x) ↔ d.Reg x
  deg {x} : d.Reg x → e.deg (f x) = d.deg x + e.deg (f ⊥)

def Bind.id (hd : d.deg ⊥ = 0) : Bind d d where
  f := _root_.id
  le := Iff.rfl
  ran _ _ := ⟨_,rfl⟩
  len_eq := by simp
  reg _ := Iff.rfl
  deg _ := by simp [hd]

def Bind.trans (p : Bind d e) (q : Bind e h) (hd : d.Reg ⊥) : Bind d h where
  f x := q.f (p.f x)
  le := q.le.trans p.le
  ran lo hi := by
    obtain ⟨y, rfl⟩ := q.ran ((q.le.mpr bot_le).trans lo) (hi.trans (q.le.mpr le_top))
    obtain ⟨x, rfl⟩ := p.ran (q.le.mp lo) (q.le.mp hi)
    exact ⟨x,rfl⟩
  len_eq x := by rw [q.len_eq _, q.len_eq (p.f ⊥), p.len_eq x, add_assoc]
  reg x := (q.reg _).trans (p.reg x)
  deg hx := by rw [q.deg ((p.reg _).mpr hx), q.deg ((p.reg _).mpr hd), p.deg hx, add_assoc]

section Arrows

variable (hc : c.MatrixLaw) {A B : S.F} {f : C.Arr}

def left (t : (c.test 1).Tight A B f) (m : f.Mono) : Bind (c.lat A) (c.lat B) where
  f x := ⟨f.map x, by rw [← t.on.tgt]; exact f.map_le_full _⟩
  le {x y} := by
    refine ⟨fun l => ?_, fun l => f.map_mono l⟩
    have hh := f.comap_mono (show f.map x ≤ f.map y from l)
    rw [m.comap_map (by rw [t.on.src]; exact x.2),
        m.comap_map (by rw [t.on.src]; exact y.2)] at hh
    exact hh
  ran {z} _ hi := by
    change z.val ≤ f.map (S.η A).full at hi
    rw [Arr.map_full t.on.src] at hi
    refine ⟨⟨f.comap z, by rw [← t.on.src]; exact f.comap_le_full _⟩, Subtype.ext ?_⟩
    exact (f.map_comap _).trans (inf_of_le_right hi)
  len_eq x := by
    change len (f.map x) = len x.val + len (f.map ⊥)
    rw [m.len_map (by rw [t.on.src]; exact x.2), f.map_bot, Cut.len_eq_zero.mpr rfl, add_zero]
  reg x := t.reg_map_mono (hc.test Form.pd_one.nonneg) m x.2
  deg {x} hx := by
    change c.deg B (f.map x) = _ + c.deg B (f.map ⊥)
    rw [f.map_bot,hc.deg_bot t.ok_tgt,add_zero]
    exact Form.ext_dot_pd fun X hX =>
      (hc.tight_of_pd Form.pd_one t X).deg_map_mono (hc.test hX.nonneg) m hx

def right (t : (c.test 1).Tight A B f) (m : f.Epi) : Bind (c.lat B) (c.lat A) where
  f x := ⟨f.comap x, by rw [← t.on.src]; exact f.comap_le_full _⟩
  le {x y} := by
    refine ⟨fun l => ?_, fun l => f.comap_mono l⟩
    have hh := f.map_mono (show f.comap x ≤ f.comap y from l)
    rw [m.map_comap (by rw [t.on.tgt]; exact x.2),
        m.map_comap (by rw [t.on.tgt]; exact y.2)] at hh
    exact hh
  ran {z} lo _ := by
    change f.comap ⊥ ≤ z.val at lo
    rw [f.comap_bot] at lo
    refine ⟨⟨f.map z, by rw [← t.on.tgt]; exact f.map_le_full _⟩, Subtype.ext ?_⟩
    change f.comap (f.map z) = _
    rw [f.comap_map,t.on.src,inf_of_le_left z.2,sup_of_le_right lo]
  len_eq x := by
    change len (f.comap x) = len x.val + len (f.comap ⊥)
    rw [f.len_comap,m,t.on.tgt,inf_of_le_right x.2, f.comap_bot]
  reg x := t.reg_comap_epi (hc.test Form.pd_one.nonneg) m x.2
  deg {x} hx := by
    change c.deg A (f.comap x) = _ + c.deg A (f.comap ⊥)
    rw [f.comap_bot,add_comm]
    refine Form.ext_dot_pd fun X hX => ?_
    rw [map_add]
    exact (hc.tight_of_pd Form.pd_one t X).deg_comap_epi (hc.test hX.nonneg) m hx

end Arrows


section Paths

variable {I J : Type} [Fintype I] [Fintype J]

/-- Steps from a to b, identifying the layers with the frames F in order. -/
structure Trail (d : Deg L (Form v)) (a b : L) (c : Chart S (Form v))
    [LinearOrder I] (F : I → S.F) where
  le : a ≤ b
  lo : I → L
  hi : I → L
  low i : a ≤ lo i
  high i : hi i ≤ b
  disj {i j} : i < j → hi i ≤ lo j
  telesc (f : L → ℝ) : ∑ i, (f (hi i) - f (lo i)) = f b - f a
  ok i : S.Ok (F i)
  step i : ∃ p : Bind (c.lat (F i)) d, p.f ⊥ = lo i ∧ p.f ⊤ = hi i

def Traced (d : Deg L (Form v)) (a b : L) (c : Chart S (Form v)) (A : Multiset S.F) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (_ : LinearOrder I) (F : I → S.F),
    (∑ i, ({F i} : Multiset S.F)) = A ∧ Nonempty (Trail d a b c F)

theorem Traced.trans {x y z : L} {U V : Multiset S.F}
    (h : Traced d x y c U) (k : Traced d y z c V) :
    Traced d x z c (U + V) := by
  obtain ⟨i,_,_,f,rfl,⟨h⟩⟩ := h
  obtain ⟨j,_,_,g,rfl,⟨k⟩⟩ := k
  let : LinearOrder (i ⊕ j) := (inferInstance : LinearOrder (Lex (i ⊕ j)))
  refine ⟨i ⊕ j, inferInstance,
    (inferInstance : LinearOrder (Lex (i ⊕ j))), Sum.elim f g, Fintype.sum_sum_type _, ⟨{
      le := h.le.trans k.le
      lo := Sum.elim h.lo k.lo
      hi := Sum.elim h.hi k.hi
      low := Sum.rec h.low (fun b => h.le.trans (k.low b))
      high := Sum.rec (fun a => (h.high a).trans k.le) k.high
      disj := ?_
      telesc := ?_
      ok := Sum.rec h.ok k.ok
      step := Sum.rec h.step k.step
    }⟩⟩
  · rintro (a|a) (b|b) lt
    · exact h.disj (Sum.Lex.inl_lt_inl_iff.mp lt)
    · exact (h.high a).trans (k.low b)
    · exact ((Sum.Lex.inl_lt_inr b a).not_gt lt).elim
    · exact k.disj (Sum.Lex.inr_lt_inr_iff.mp lt)
  · intro p
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, h.telesc, k.telesc]
    ring

lemma match_labels {α : Type*} {f : I → α} {g : J → α}
    (h : (∑ j, ({g j} : Multiset α)) = Finset.univ.val.map f) :
    ∃ e : I ≃ J, ∀ i, g (e i) = f i := by
  classical
  have eq : Finset.univ.val.map g = Finset.univ.val.map f := by
    rw [← h, ← Multiset.sum_map_singleton (Finset.univ.val.map g), Multiset.map_map]
    rfl
  have card (a) : Fintype.card {i // f i = a} = Fintype.card {j // g j = a} := by
    rw [Fintype.card_subtype, Fintype.card_subtype]
    simp_rw [eq_comm (b := a)]
    have m := congrArg (Multiset.count a) eq.symm
    rw [Multiset.count_map,Multiset.count_map] at m
    exact m
  exact ⟨_,Equiv.ofFiberEquiv_map (fun a => Fintype.equivOfCardEq (card a))⟩

lemma Traced.trail {x y : L} {f : I → S.F}
    (h : Traced d x y c (Finset.univ.val.map f)) :
    ∃ _ : LinearOrder I, Nonempty (Trail d x y c f) := by
  obtain ⟨j,_,_,g,eq,⟨t⟩⟩ := h
  obtain ⟨e,r⟩ := match_labels eq
  let : LinearOrder I := LinearOrder.lift' e e.injective
  exact ⟨LinearOrder.lift' e e.injective,⟨{
    le := t.le
    lo := t.lo ∘ e
    hi := t.hi ∘ e
    low i := t.low _
    high i := t.high _
    disj h := t.disj h
    telesc p := (e.sum_comp _).trans (t.telesc p)
    ok i := r i ▸ t.ok (e i)
    step i := by rw [← r i]; exact t.step _
  }⟩⟩

end Paths


theorem trace_tree (hc : c.MatrixLaw) {U} {A : S.F}
    (t : (c.test 1).Tree A U) (p : Bind (c.lat A) d) :
    Traced d (p.f ⊥) (p.f ⊤) c U := by
  induction t with
  | @empty A _ h =>
    have eq : (⊤ : (S.η A).Lat) = ⊥ := Subtype.ext h
    rw [eq]
    exact ⟨Fin 0,inferInstance,inferInstance,Fin.elim0,by simp,⟨{
      le := le_rfl
      lo := Fin.elim0
      hi := Fin.elim0
      low i := Fin.elim0 i
      high i := Fin.elim0 i
      disj := fun {i} => Fin.elim0 i
      telesc := by simp
      ok i := Fin.elim0 i
      step i := Fin.elim0 i
    }⟩⟩
  | @single A a =>
    exact ⟨Fin 1,inferInstance,inferInstance,fun _ => A,by simp,⟨{
      le := p.le.mpr bot_le
      lo _ := p.f ⊥
      hi _ := p.f ⊤
      low _ := le_rfl
      high _ := le_rfl
      disj := fun h => (h.ne (Subsingleton.elim ..)).elim
      telesc := by simp
      ok _ := a
      step _ := ⟨p,rfl,rfl⟩
    }⟩⟩
  | @split A B D f g t u tf tg ses _ _ ih ih' =>
    let l := left hc tf ses.mono
    let r := right hc tg ses.epi
    have a : Traced d (p.f (l.f ⊥)) (p.f (l.f ⊤)) c t :=
      ih (l.trans p (hc.bot tf.ok_src))
    have b : Traced d (p.f (r.f ⊥)) (p.f (r.f ⊤)) c u :=
      ih' (r.trans p (hc.bot tg.ok_tgt))
    rw [show l.f ⊥ = ⊥ from Subtype.ext f.map_bot,
        show l.f ⊤ = r.f ⊥ from Subtype.ext ((Arr.map_full tf.on.src).trans
          (ses.eq.trans g.comap_bot.symm))] at a
    rw [show r.f ⊤ = ⊤ from Subtype.ext ((Arr.comap_full tg.on.tgt).trans
      (congrArg _ tg.on.src))] at b
    exact a.trans b
  | @isom A B f t e _ ih =>
    let r := right hc e.toTight e.iso.epi
    rw [← show r.f ⊥ = ⊥ from Subtype.ext (f.comap_bot.trans e.iso.mono),
        ← show r.f ⊤ = ⊤ from Subtype.ext ((Arr.comap_full e.on.tgt).trans
          (congrArg _ e.on.src))]
    exact ih (r.trans p (hc.bot e.ok_tgt))


private lemma embed {f : L → M} (surj : Function.Surjective f)
    (le : ∀ {x y}, f x ≤ f y ↔ x ≤ y) (l : ∀ x, len (f x) = len x) :
    Embed 1 f where
  nonneg := zero_le_one
  top := top_unique (by obtain ⟨z,h⟩ := surj ⊤; rw [← h]; exact le.mpr le_top)
  mono := fun _ _ h => le.mpr h
  len_eq x := by rw [one_mul,l]
  inf x y := by
    refine le_antisymm (le_inf (le.mpr inf_le_left) (le.mpr inf_le_right)) ?_
    obtain ⟨z,h⟩ := surj (f x ⊓ f y)
    rw [← h]
    exact le.mpr (le_inf (le.mp (h.le.trans inf_le_left)) (le.mp (h.le.trans inf_le_right)))

variable {I : Type} [Fintype I] {F : I → S.F}

lemma Trail.graded [LinearOrder I] (t : Trail d ⊥ ⊤ c F) (hc : c.MatrixLaw) :
    ∃ r : FChain L, d.ChainReg r ∧
      ∃ f, (c.latProd F).Transfer (d.grade r) 1 f := by
  choose p plo phi using t.step
  let r : FChain L := {
    ι := I
    lo i := (p i).f ⊥
    hi i := (p i).f ⊤
    le i := (p i).le.mpr bot_le
    disjoint := by intro _ _ h; rw [plo,phi]; exact t.disj h
    telesc := by simpa only [plo,phi] using t.telesc
  }
  let : ∀ i : r.ι, Fact (r.lo i ≤ r.hi i) := fun i => ⟨r.le i⟩
  refine ⟨r, ⟨fun i => ((p i).reg _).mpr (hc.bot (t.ok i)),
    fun i => ((p i).reg _).mpr (hc.full (t.ok i))⟩, ?_⟩
  let g (x : RProd fun i => (S.η (F i)).Lat) : r.Gr :=
    fun i => ⟨(p i).f (x i), (p i).le.mpr bot_le, (p i).le.mpr le_top⟩
  have surj : Function.Surjective g := by
    intro y
    choose x h using fun i => (p i).ran (y i).2.1 (y i).2.2
    exact ⟨x,funext (fun i => Subtype.ext (h i))⟩
  refine ⟨g,{
    toEmbed := embed surj (forall_congr' (fun i => (p i).le)) ?_
    pos := zero_lt_one
    iff x := forall_congr' (fun i => (p i).reg _)
    deg := ?_
    range := fun _ => surj _
  }⟩
  · intro x
    rw [WProd.len_eq,WProd.len_eq]
    refine Finset.sum_congr rfl fun i _ => congrArg (_ * ·) ?_
    rw [len_Icc]
    exact sub_eq_iff_eq_add.mpr ((p i).len_eq _)

  · intro x hx
    rw [Deg.deg_grade,one_smul,Chart.latProd,Deg.deg_wprod]
    refine Finset.sum_congr rfl fun i _ => ?_
    change d.deg ((p i).f _) - d.deg ((p i).f _) = (1:ℝ) • _
    rw [(p i).deg (hx i),add_sub_cancel_right,one_smul]


public theorem supply [GradedEI.{1}] : HiddenEI := by
  constructor
  intro C _ _ _ S b v c A I _ F e law good tree
  have hc : c.MatrixLaw := .of_pd (fun X hx => law X hx.nonneg)
  have tr : Traced (c.lat A) ⊥ ⊤ c _ := trace_tree hc tree (Bind.id good.deg_bot)
  obtain ⟨_,⟨t⟩⟩ := tr.trail
  obtain ⟨r,hr,f,hf⟩ := t.graded hc
  have q : (c.latProd F).Ineq e := (hf.ineq _).mp (by
    rw [one_smul]
    exact GradedEI.grade good.toEBase good.ineq hr)
  refine ⟨q,fun X hx sm => ⟨?_,hf.eClosed.mp (good.closed_grade hr)⟩⟩
  have base (i) : (c.lat (F i)).EBase :=
    ⟨(hc.law (t.ok i)).comap Subtype.val rfl (fun _ _ => rfl) (fun _ _ => rfl),
      hc.full (t.ok i)⟩
  apply q.ei (Deg.eBase_wprod _ base) good.symm hx
  rw [Chart.latProd, Deg.wprod_test]
  exact (Deg.small_wprod_iff _ (fun i => (base i).test hx.nonneg)).mpr sm

end OAI.NumberTheory.BSD.RADCOM.C11.HiddenEI
