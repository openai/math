module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Desk.Ostinato

/-!
# Playing a score
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

variable {lens : Unit} [Observer lens]

namespace Desk

open Filter NumberField Thin Film
open scoped Topology ENNReal RealInnerProductSpace
open Real (log exp)

set_option autoImplicit false

namespace Ostinato

open Ridge

variable (s : Ostinato)

def count := Fintype.card s.Col
lemma count_eq : s.count = s.P.d * s.t := by
  change Fintype.card (s.P.frame.Index × Fin s.t) = _
  rw [Fintype.card_prod,s.P.dim,Fintype.card_fin]

def fee (Y Z : Report) :=
  Z.height * s.C.arch + s.k * (Y.height * s.C.arch) +
    s.count * (s.mint.base + s.mint.pad (s.D * log 2))

def income (Y Z : Report) :=
  Z.entropy * s.C.arch + s.k * (Y.entropy * s.C.arch) + s.count * s.mint.cap

variable [VerticalSystem] [SaveAPI] {V : Venue} {L : Type} [Finite L] [Nonempty L]
  {T : Teller V} {Y Z : Report}

def bar (d : Clock) : Post := ⟨d,s.o⟩

lemma entrance (land : s.P.F ∈ V.fields) (acc : T.Access s.P) (hy : s.low.Has T Y) (hz : s.high.Has T Z) {ε} (he : 0 < ε) :
    ∃ n : ℕ, 0 < n ∧ ∃ (L : Type) (_ : Finite L) (_ : Nonempty L)
      (A : Stack V L) (d : Clock) (x : L → Fin n → s.Data),
      s.Book (focus A d) x ∧ Till T A (s.bar d) (info x) (n * (s.fee Y Z + ε)) ∧
      energy A (s.bar d) (info x) = n * s.income Y Z ∧
      energy A (s.bar d) (info (choir s.up ∘ x)) = n * (Z.entropy * s.C.arch) ∧
      ∀ i, energy A (s.bar d) (info (choir (s.down i) ∘ x)) = n * (Y.entropy * s.C.arch) := by
  let z := (Z.entropy * s.C.arch)
  let y := Y.entropy * s.C.arch
  let t : Unit ⊕ (s.Rows ⊕ s.Col) → Ticket :=
    Sum.elim (fun _ => s.high.ticket z)
      (Sum.elim (fun _ => s.low.ticket y) (fun _ => s.mint.ticket s.mint.cap))
  obtain ⟨ma,mc⟩ := s.mint.mint T land acc s.scaleOK
  obtain ⟨n,pos,L,_,_,A,a,p,h⟩ := T.roll_out (t := t) (by
    rintro (_|(_|_))
    · exact hz.1
    · exact hy.1
    · exact ma) he
  have bound : ∑ᶠ i, T.credit (t i) ≤ s.fee Y Z := by
    simp only [finsum_eq_sum_of_fintype,Fintype.sum_sum_type,t,
      Sum.elim_inl,Sum.elim_inr,Fintype.card_unit,Nat.cast_one,one_mul,
      Finset.sum_const,Finset.card_univ,
      nsmul_eq_mul,Rows,Fintype.card_fin,fee,← add_assoc]
    exact add_le_add (add_le_add hz.2 (mul_le_mul_of_nonneg_left hy.2 (by positivity)))
      (mul_le_mul_of_nonneg_left mc (by positivity))
  let d : Clock := 0
  obtain ⟨first,top,top'⟩ := s.high.peel (h (.inl ())).2 (h _).1
  choose chip stamp stamp' using fun j =>
    Mint.peel (m := s.mint) (h (.inr (.inr j))).2 (h _).1
  have k (i) : ∃ f : L → Fin n → s.P.Die s.low.N,
      s.low.Written (focus A d) (choir Subtype.val ∘ f) ∧
      a (.inr (.inl i)) = ⟨s.bar d,info (choir Subtype.val ∘ f),n*y⟩ := by
    obtain ⟨f,w,e⟩ := Leaf.peel (r := s.low) (h (.inr (.inl i))).2 (h _).1

    obtain ⟨g,hg,b,w⟩ := w.normalize
    rw [← hg] at e
    exact ⟨fun l j => ⟨g l j,b j l⟩,w,e⟩
  choose f row row' using k
  let x : L → Fin n → s.Data := fun l k => ⟨first l k, fun i => f i l k, fun j => chip j l k⟩
  let b : Unit ⊕ (s.Rows ⊕ s.Col) → Code L :=
    Sum.elim (fun _ => info (choir s.up ∘ x))
      (Sum.elim (fun i => info (choir (s.down i) ∘ x)) (fun j => info (choir (s.cash j) ∘ x)))
  let e : Unit ⊕ (s.Rows ⊕ s.Col) → ℝ := fun i => n * (
    Sum.elim (fun _ => z) (Sum.elim (fun _ => y) (fun _ => s.mint.cap)) i)
  rw [show a = fun i => ⟨s.bar d,b i,e i⟩ from funext (by
    rintro (_|(_|_))
    · exact top'
    · exact row' _
    · exact stamp' _)] at p
  have unit (i) : energy A (s.bar d) (b i) = e i := by
    have r := p.ready
    rw [(Multiset.exists_cons_of_mem ((mem_roll _ _).mpr ⟨i,rfl⟩)).choose_spec] at r
    exact r.energy
  have q := (show Purse T A (roll (fun i => ⟨s.bar d,b i,e i⟩) + 0) (n * (s.fee Y Z + ε)) by
    rw [add_zero]; exact p.cost (by gcongr)).combine rfl

  rw [show ⨆ i, b i = info x by rw [s.ensemble]; simp [b,iSup_sum,bank],
    show ∑ᶠ i, e i = n * s.income Y Z by
      simp [finsum_eq_sum_of_fintype,e,income,y,z,count,Rows]; ring] at q
  exact ⟨_,pos,_,inferInstance,inferInstance,A,d,x,⟨top,row,stamp⟩,q.till,q.singleton_energy,
    unit (.inl ()),fun i => unit (.inr (.inl i))⟩

variable {A : Stack V L} {x : Code L} {d : Clock} {c : ℝ}

omit [SaveAPI] in
lemma turn {I J : Type} [Nonempty J]
    (what : I → Code L) (value charge : J → ℝ) (OK : I → J → Prop)
    (single : ∀ i, ∀ B, focus A d ≤ focus B d →
      (∀ y ≤ x, energy B (s.bar d) y ≤ energy A (s.bar d) y) →
      ∀ c', Till T B (s.bar d) x c' →
      ∃ j R, OK i j ∧ value j = energy B (s.bar d) (what i) ∧
        Tail B R (s.bar d) x (what i) ∧ Till T R (s.bar d) x (c' - charge j))
    (p : Till T A (s.bar d) x c) (D : Finset I) :
    ∃ (B : Stack V L) (z : I → J),
      focus A d ≤ focus B d ∧ (∀ y ≤ x, energy B (s.bar d) y ≤ energy A (s.bar d) y) ∧
      Till T B (s.bar d) x (c - ∑ i ∈ D, charge (z i)) ∧
      energy B (s.bar d) x + ∑ i ∈ D, value (z i) = energy A (s.bar d) x ∧
      ∀ i ∈ D, OK i (z i) ∧ ∀ w : View V, w.Silent (focus B d) s.o (what i) := by
  classical
  induction D using Finset.induction_on with
  | empty => exact ⟨A,Classical.arbitrary _,le_rfl,fun _ _ => le_rfl,
      by simpa,by simp,by simp⟩
  | insert i D hi ih =>
    obtain ⟨_,z,h,k,p,e,f⟩ := ih
    obtain ⟨j,R,ok,v,t,q⟩ := single i _ h k _ p
    let z' := Function.update z i j
    have zi : z' i = j := Function.update_self ..
    have zk a (ha : a ∈ D) : z' a = z a := Function.update_of_ne (by grind) ..
    have sum (g : J → ℝ) :
        ∑ a ∈ insert i D, g (z' a) = g j + ∑ a ∈ D, g (z a) := by
      rw [Finset.sum_insert hi,zi]
      exact congrArg (_ + ·) (Finset.sum_congr rfl fun a ha => congrArg g (zk a ha))
    refine ⟨R,z',h.trans t.focus, fun _ l => (t.down l).trans (k _ l),?_,?_,?_⟩
    · rw [sum,add_comm, ← sub_sub]
      exact q
    · rw [sum, v, ← add_assoc,t.split]; exact e
    · simp only [Finset.mem_insert,forall_eq_or_imp,zi]
      refine ⟨⟨ok,t.spent⟩,fun a ha => ?_⟩
      rw [zk a ha]
      exact ⟨(f a ha).1,fun w => ((f a ha).2 w).more (w.free t.focus)⟩

lemma exit {n : ℕ} (hn : 0 < n) (p : Till T A (s.bar d) x c) (r : L → Fin n → s.Data)
    (h : s.Book (focus A d) r) (le : info r ≤ x)
    (cl : ∀ v ≥ focus A d, ∀ w : View V, w.p = s.q →
      w.Silent v s.o (info (choir s.up ∘ r)) ∨ w.Silent v s.o (s.bank r) →
      w.Quiet v s.o x) :
    energy A (s.bar d) x ≤ energy A (s.bar d) (info (choir s.up ∘ r)) ∧
    ∃ (u : s.Rows → Report) (e : s.Col → ℝ),
      (∀ i, s.low.Has T (u i) ∧
        n * ((u i).entropy*s.C.arch) ≤ energy A (s.bar d) (info (choir (s.down i) ∘ r))) ∧
      (∀ j, e j ≤ s.mint.cap) ∧
      n * ((∑ i, (u i).entropy*s.C.arch) + ∑ j, e j) = energy A (s.bar d) x ∧
      n * ((∑ i, (u i).height*s.C.arch) + ∑ j, s.mint.floor (e j)) ≤ c := by
  constructor
  · obtain ⟨_,t,q⟩ := p.reveal ((info_map_le r (choir s.up)).trans le)
    rw [← t.split,q.exhaust s.q (fun _ => cl _ t.focus _ rfl (.inl (t.spent _))),
      zero_add]
  obtain ⟨B,u,ab,_,q,b,ru⟩ := s.turn (fun i => info (choir (s.down i) ∘ r))
    (fun v : Report => n * (v.entropy*s.C.arch)) (fun v => n * (v.height*s.C.arch))
    (fun i v => s.low.Has T v ∧ n * (v.entropy*s.C.arch) ≤ energy A (s.bar d)
      (info (choir (s.down i) ∘ r)))
    (by
      intro i _ g k _ v
      have l := (info_map_le r (choir (s.down i))).trans le
      obtain ⟨_,_,a,b,t,q⟩ := v.send hn (r := s.low) ((h.row i).more g) l
      exact ⟨_,_,⟨a,b.le.trans (k _ l)⟩,b,t,q⟩) p Finset.univ
  obtain ⟨D,e,bd,_,p,v,re⟩ := s.turn (fun j => info (choir (s.cash j) ∘ r))
    (fun a => n * a) (fun a => n * s.mint.floor a)
    (fun _ a => a ≤ s.mint.cap)
    (by
      intro j B g _ _ v
      have he : energy B (s.bar d) (info (choir (s.cash j) ∘ r)) = n * _ :=
        (mul_div_cancel₀ _ (by positivity)).symm
      obtain ⟨a,_,t,q⟩ := Mint.punch (m := s.mint) v hn ((h.stamp j).more (ab.trans g))
        ((info_map_le ..).trans le) he
      exact ⟨_,_,a,he.symm,t,q⟩) q Finset.univ
  simp only [Finset.mem_univ,true_implies] at ru re
  have z := p.exhaust s.q (fun _ => cl _ (ab.trans bd) _ rfl (.inr
    ((View.Face.iSup (fun i => ((ru i).2 _).more (View.free _ bd))).sup
      (View.Face.iSup (fun j => (re j).2 _)))))
  rw [z,zero_add] at v
  refine ⟨u,e,fun i => (ru i).1,fun j => (re j).1,?_,
    sub_nonneg.mp (by rw [mul_add, Finset.mul_sum,Finset.mul_sum,← sub_sub]; exact p.nonneg)⟩
  rw [mul_add,Finset.mul_sum,Finset.mul_sum]
  rw [v,add_comm]; exact b

lemma raw (land : s.P.F ∈ V.fields) (acc : T.Access s.P) (look : s.Look V)
    (hy : s.low.Has T Y) (hz : s.high.Has T Z) {ε} (he : 0 < ε) :
    ∃ (Z' : Report) (u : s.Rows → Report) (e : s.Col → ℝ),
      s.final.Has T Z' ∧ (∀ i, s.low.Has T (u i) ∧ (u i).entropy ≤ Y.entropy) ∧
      (∀ j, e j ≤ s.mint.cap) ∧
      s.income Y Z ≤ Z'.entropy*s.C.arch +
        ((∑ i, (u i).entropy*s.C.arch) + ∑ j, e j) + s.loss*s.C.arch ∧
      s.income Y Z ≤ Z'.entropy*s.C.arch + Z.entropy*s.C.arch + s.loss*s.C.arch ∧
      (∑ i, (u i).height*s.C.arch) + (∑ j, s.mint.floor (e j)) ≤
        s.fee Y Z + ε - Z'.height*s.C.arch := by
  obtain ⟨n,pos,_,_,_,_,_,x,h,p,r,rh,ri⟩ := s.entrance land acc hy hz he
  obtain ⟨_,_,_,B,d,j,z,y,k,w,q,f,g,cl,loss,down⟩ := s.prepare look h p
  obtain ⟨v,D,hv,ev,t,p⟩ := q.send pos (r := s.final) w g
  change n * (v.entropy * s.C.arch) = energy B (s.bar d) (info y) at ev
  obtain ⟨hi,u,e,ru,re,b,c⟩ := s.exit pos p (x ∘ j) (k.keeps (.more t.focus)) f
    (fun _ l _ hp h => cl _ (t.focus.trans l) _ hp
      ((t.spent _).more (View.free _ l)).quiet (h.imp View.Face.quiet View.Face.quiet))
  have pos' : 0 < (n:ℝ) := by positivity
  refine ⟨v,u,e,hv,?_,re,?_,?_,?_⟩
  · exact fun i => ⟨(ru i).1, le_of_mul_le_mul_right (le_of_mul_le_mul_left
      ((ru i).2.trans ((t.down ((info_map_le ..).trans f)).trans
        ((down _ (info_map_le x (choir (s.down i)))).trans_eq (ri i)))) pos') s.C.arch_pos⟩
  · apply le_of_mul_le_mul_left _ pos'
    rw [mul_add,mul_add,b,ev,add_comm (energy B ..),← r,← mul_assoc]
    exact loss.trans (add_le_add t.split.ge le_rfl)
  · apply le_of_mul_le_mul_left _ pos'
    have h := hi.trans ((t.down ((info_map_le ..).trans f)).trans
      ((down _ (info_map_le x (choir s.up))).trans_eq rh))
    rw [mul_add,mul_add,ev,← r,add_comm (energy B ..),← mul_assoc _ s.loss]
    exact loss.trans (add_le_add (t.split.ge.trans (add_le_add h le_rfl)) le_rfl)
  · apply le_of_mul_le_mul_left _ pos'
    rw [mul_sub]
    exact c

theorem cadence (land : s.P.F ∈ V.fields) (acc : T.Access s.P) (look : s.Look V)
    {u G : ℝ} (hu : 0 < u)
    (fine : u * (s.count * s.mint.pad (s.D * log 2)) ≤ s.loss * s.C.arch)
    (price : 0 < s.t → u * s.mint.rate ≤ G)
    (hy : s.low.Has T Y) (hz : s.high.Has T Z) {ε} (he : 0 < ε) :
    ∃ Y' Z' : Report, ∃ loss : ℝ,
      (∀ v c : ℝ, ∃ Y₁, s.low.Has T Y₁ ∧
        v * Y₁.height - c * Y₁.entropy ≤ v * Y'.height - c * Y'.entropy) ∧
      s.final.Has T Z' ∧ 0 ≤ loss ∧ Y'.entropy ≤ Y.entropy ∧
      Z.entropy + s.k * (Y.entropy - Y'.entropy) + loss - s.loss ≤ Z'.entropy ∧
      s.k * Y.entropy + s.P.d * s.t * log s.q.val - s.loss ≤ Z'.entropy ∧
      u * (Z'.height - Z.height) ≤
        s.k * u * (Y.height - Y'.height) + G * loss + s.loss + ε := by
  have ha := s.C.arch_pos
  have hk : 0 < (s.k:ℝ) := by exact_mod_cast s.many
  obtain ⟨_,v,e,hz',y,h,mix,solo,f⟩ := s.raw land acc look hy hz (div_pos (mul_pos he ha) hu)
  let R : Report := ⟨(∑ i, (v i).entropy)/s.k,(∑ i, (v i).height)/s.k⟩
  have en : s.k * R.entropy = ∑ i, (v i).entropy := mul_div_cancel₀ _ hk.ne'
  have ht : s.k * R.height = ∑ i, (v i).height := mul_div_cancel₀ _ hk.ne'
  let l := (∑ j, (s.mint.cap - e j)) / s.C.arch
  have l0 : 0 ≤ l :=
    div_nonneg (Finset.sum_nonneg fun j _ => sub_nonneg.mpr (h j)) ha.le
  have vl : ∑ j, (s.mint.cap - e j) = l * s.C.arch :=
    (div_mul_cancel₀ _ ha.ne').symm
  have cap : s.count * s.mint.cap = s.P.d * s.t * log s.q.val * s.C.arch := by
    rw [s.count_eq,Nat.cast_mul]
    rcases s.t.eq_zero_or_pos with r|r
    · simp [r]
    · rw [Mint.cap,s.two r]; dsimp [mint]; ring
  refine ⟨R,_,l,?_,hz',l0,?_,?_,?_,?_⟩
  · intro a b
    have : Nonempty s.Rows := ⟨⟨0,s.many⟩⟩
    have le : ∑ i, (a*(v i).height - b*(v i).entropy) ≤
        ∑ _i : s.Rows, (a*R.height-b*R.entropy) := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fin, ← en, ← ht]
      exact le_of_eq (by ring)
    obtain ⟨i,_,h⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty le
    exact ⟨_,(y i).1,h⟩
  · apply le_of_mul_le_mul_left _ hk
    rw [en]
    simpa [Rows] using Finset.sum_le_sum (s := Finset.univ) fun i _ => (y i).2
  · apply le_of_mul_le_mul_right _ ha
    rw [income, ← Finset.sum_mul, ← en] at mix
    rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← count] at vl
    linear_combination mix - vl
  · apply le_of_mul_le_mul_right _ ha
    rw [income,cap] at solo
    linear_combination solo
  · have cost : u * s.mint.rate * l ≤ G*l := by
      rcases s.t.eq_zero_or_pos with r|r
      · have : IsEmpty s.Col := ⟨fun j => (Fin.pos j.2).ne' r⟩
        simp [l]
      · exact mul_le_mul_of_nonneg_right (price r) l0
    apply le_of_mul_le_mul_right _ ha
    simp only [Mint.floor,Finset.sum_sub_distrib, ← Finset.sum_mul, ← ht,fee] at f
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← count,← Finset.mul_sum,vl] at f
    linear_combination (mul_le_mul_of_nonneg_left f hu.le) + fine +
      mul_le_mul_of_nonneg_right cost ha.le + mul_div_cancel₀ (ε*s.C.arch) hu.ne'

end Ostinato

end Desk

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
