module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Resolve.Grid
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Resolve.Principalization

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Resolve

open BSD.Common AlgebraicGeometry CategoryTheory

variable {k : Type} [Field k] {A B D : Stage k} {m n : ℕ}
    {r : ℕ}

lemma clean_top {R : Type} [CommRing R] [Algebra k R] :
    Clean k (⊤ : Ideal R) := ⟨0,by constructor <;> simp [sq]⟩

namespace Idl

variable {X : Sch k}

def Rank (I : Idl X) (r : ℕ) : Prop :=
  ∀ x ∈ I.V, Nonempty (Grid k r (I.st x))

lemma zero_rank (I : Idl X) : I.Rank 0 :=
  fun _ _ => ⟨⟨Fin.elim0,fun i => i.elim0,Fin.elim0,fun i => i.elim0⟩⟩

variable [Nice X] [CharZero k] {I : Idl X}

attribute [local instance] ground

private lemma Rank.glue (h : I.Rank r) :
    ∃ L J : Idl X,
      (∀ x ∉ I.V, L.st x = ⊤ ∧ J.st x = ⊤) ∧
      ∀ x (a : Grid k r (I.st x)), L.st x = a.live ∧ J.st x = a.residual := by
  have pt x : ∃ l j : Ideal (X.stalk x),
      (x ∉ I.V → l = ⊤ ∧ j = ⊤) ∧
      ∀ a : Grid k r (I.st x), l = a.live ∧ j = a.residual := by
    by_cases m : x ∈ I.V
    · obtain ⟨a⟩ := h x m
      exact ⟨_,_,fun n => (n m).elim, fun b => ⟨a.live_unique b m,a.residual_eq b⟩⟩

    · have e := (I.not_mem x).mp m
      exact ⟨⊤,⊤,fun _ => ⟨rfl,rfl⟩,fun a =>
        ⟨(top_unique (e.ge.trans le_sup_left)).symm,(a.residual_unit e).symm⟩⟩
  choose l j top eq using pt
  have loc x : ∃ c : X.AffChart, x ∈ c.opens ∧ ∃ u v : Ideal c.S,
      ∀ y (m : y ∈ c.opens), u.map (c.germ m) = l y ∧ v.map (c.germ m) = j y := by
    by_cases m : x ∈ I.V
    · obtain ⟨a⟩ := h x m
      obtain ⟨c,hx,f,-,p,n,-⟩ := par_spread (fun _ => I) a.par a.mem (V:=⊤) trivial
      obtain ⟨d,g⟩ := (par_iff _).mp p
      let b : Grid k r (I.val c.pt) := ⟨f,n,d,g⟩
      have := chart_fine c
      refine ⟨c,hx,b.live,b.residual,fun y m => ?_⟩
      obtain ⟨b',e⟩ := b.map (loc_gr c m) (I.gr c m)
      rw [(eq y b').1,(eq y b').2]
      exact e
    · obtain ⟨c,hx,o⟩ := Sch.exists_affChart_le
        (show x ∈ (⟨_,I.closed.isOpen_compl⟩ : X.scheme.left.Opens) from m)
      exact ⟨c,hx,⊤,⊤,fun y m => by rw [Ideal.map_top,(top y (o m)).1,(top y (o m)).2]; simp⟩

  have g : Patch l := fun x =>
    let ⟨c,m,_,_,w⟩ := loc x; ⟨c,m,_,fun y h => (w y h).1⟩
  have f : Patch j := fun x =>
    let ⟨c,m,_,_,w⟩ := loc x; ⟨c,m,_,fun y h => (w y h).2⟩
  obtain ⟨L,e⟩ := g.realized Nice.qp
  obtain ⟨J,z⟩ := f.realized Nice.qp
  exact ⟨L,J,by simpa only [e,z] using top,by simpa only [e,z] using eq⟩

def Active (I : Idl X) (r : ℕ) : Prop :=
  ∀ x ∈ I.V, ∃ a : Grid k r (I.st x), a.panel ≠ I.st x

lemma Rank.split (h : I.Rank r) :
    ∃ D L : Idl X, D.Neat ∧ L.Active r ∧ I = D * L ∧ ∀ x ∈ D.V, x ∉ L.V := by
  classical
  obtain ⟨L,_,u,e⟩ := h.glue
  let D := I.quotient L
  have pt x :
      Clean k (D.st x) ∧ I.st x = D.st x * L.st x ∧
      (L.st x ≠ ⊤ → D.st x = ⊤ ∧ ∃ a : Grid k r (L.st x), a.panel ≠ L.st x) := by
    rw [show D = I.quotient L from rfl,st_quotient Nice.qp]

    have g : col (I.st x) ⊤ = I.st x :=
      eq_of_forall_le_iff fun _ => by rw [le_col,← Ideal.one_eq_top,mul_one]
    by_cases m : x ∈ I.V
    · obtain ⟨a⟩ := h x m
      rw [(e x a).1,a.live_eq m]
      by_cases p : a.panel = I.st x
      · rw [_root_.ite_eq_left p]
        rw [g]
        exact ⟨p ▸ a.par.clean,by rw [← Ideal.one_eq_top,mul_one], by simp⟩
      · rw [_root_.ite_eq_right p]
        rw [col_top.mpr le_rfl]
        exact ⟨clean_top, by rw [← Ideal.one_eq_top,one_mul], fun _ => ⟨rfl,a,p⟩⟩
    · rw [(u x m).1,g,(I.not_mem _).mp m]
      simp [clean_top]
  exact ⟨D,L,fun x => (pt x).1,fun x m => ((pt x).2.2 m).2,
    ext (fun x => (pt x).2.1),fun x m n => m ((pt x).2.2 n).1⟩

lemma Active.residual (h : I.Active r) :
    ∃ J : Idl X, J ≤ I ∧ ∀ x ∈ I.V, ∃ a : Grid k r (I.st x),
      J.st x = a.residual ∧ (Clean k (I.st x) → x ∉ J.bad 2) := by
  have w : I.Rank r := fun x m => ⟨(h x m).choose⟩
  obtain ⟨_,J,_,e⟩ := w.glue

  refine ⟨J,fun x => ?_,fun x m => ?_⟩
  · by_cases m : x ∈ I.V
    · obtain ⟨a⟩ := w x m
      rw [(e x a).2]
      exact a.le
    · rw [(I.not_mem _).mp m]
      exact le_top
  · obtain ⟨a,p⟩ := h x m
    refine ⟨a,(e x a).2, fun c g => p (a.spans m c ?_)⟩
    rw [← (e x a).2,← st_diff,← mem, ← bad_one,bad_diff Nat.one_pos]
    exact g

end Idl

lemma Track.trace_closed (t : Track A B) : IsClosed t.trace := by
  induction t with
  | nil => exact isClosed_empty
  | snoc t b ih =>
    have := t.proper
    exact ih.union (t.p.scheme.left.isClosedMap _ b.C.closed)

lemma Track.sm_bij (t : Track A B) {y} (h : im t.p y ∉ t.trace) :
    Function.Bijective (sm t.p (q:=y) rfl) := by
  obtain ⟨_,u,o,e⟩ := exists_op t.trace_closed.isOpen_compl
  obtain ⟨w,p⟩ := t.away (v:=u) (fun x => e.subset (Set.mem_range_self x))
  obtain ⟨z,g⟩ := (mem_pb p y).mpr (e.symm.subset h)
  have := op_pb p
  have : Op (w ≫ t.p) := by rwa [p.w,Category.id_comp]
  rw [← Function.Bijective.of_comp_iff' (sm_open w g)]
  change Function.Bijective ((sm w g).comp _)
  rw [← sm_comp]
  exact sm_open _ _

lemma clean_map {R S : Type} [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
    [Fine k R] [Fine k S] {p : R →ₐ[k] S} (h : Function.Bijective p) {I : Ideal R} :
    Clean k (I.map p) ↔ Clean k I := by
  let q := Ideal.Quotient.mkₐ k (I.map p)
  have e : ker q = I.map p := Ideal.mk_ker
  have g : ker (q.comp p) = I := by
    change (ker q).comap p = I
    rw [e,Ideal.comap_map_of_bijective _ h]
  have s : Function.Surjective q := Ideal.Quotient.mkₐ_surjective _ _
  exact (e ▸ clean_ker_iff s).trans (g ▸ clean_ker_iff (p:=q.comp p) (s.comp h.2)).symm

/-- Progress towards embedded (weak) resolution. We allow dropping
parts of the scheme; only requiring preservation over the smooth locus,
where we strictly avoid modification. -/
structure Repair (t : Track A B) (I : Idl A.X) (J : Idl B.X) : Prop where
  sub : I.pull t.p ≤ J
  off (x) : Clean k (I.st x) → x ∉ t.trace
  exact (y) : Clean k (I.st (im t.p y)) → (I.pull t.p).st y = J.st y

namespace Repair

variable {t : Track A B} {u : Track B D}
  {I : Idl A.X} {J : Idl B.X} {K : Idl D.X}

lemma nil (I : Idl A.X) : Repair .nil I I := ⟨le_rfl,fun _ _ => id,fun _ _ => rfl⟩

lemma clean (h : Repair t I J) (y) (c : Clean k (I.st (im t.p y))) :
    Clean k (J.st y) := by
  rwa [← h.exact y c, Idl.st_pull _ _ rfl,clean_map (t.sm_bij (h.off _ c))]

lemma comp (h : Repair t I J) (g : Repair u J K) :
    Repair (t.comp u) I K := by
  refine ⟨?_,fun x c => ?_,fun y c => ?_⟩
  · rw [Track.p_comp,Idl.pull_comp]
    exact (Idl.pull_mono h.sub _).trans g.sub
  · rw [Track.trace_comp]
    rintro (b|⟨y,b,rfl⟩)
    · exact h.off x c b
    · exact g.off y (h.clean _ c) b
  · rw [Track.p_comp,im_comp] at c
    rw [Track.p_comp, Idl.pull_comp,← g.exact y (h.clean _ c), Idl.st_pull _ _ rfl,
      Idl.st_pull J, h.exact _ c]

lemma disjoint (h : Repair t I J) (j : J.Neat)
    {L : Idl A.X} (n : L.Neat) (d : ∀ x ∈ L.V, x ∉ I.V) :
    Repair t (L*I) (L.pull t.p * J) ∧ (L.pull t.p * J).Neat := by
  have e x (c : Clean k ((L*I).st x)) : Clean k (I.st x) := by
    by_cases m : x ∈ L.V
    · rw [(Idl.not_mem _ _).mp (d x m)]
      exact clean_top
    · rwa [Idl.st_mul,(Idl.one _ _).mp m, one_mul] at c
  refine ⟨⟨?_,fun x c => h.off x (e x c),fun y c => ?_⟩,fun y => ?_⟩
  · rw [Idl.pull_mul]
    exact fun _ => Ideal.mul_mono le_rfl (h.sub _)
  · rw [Idl.pull_mul,Idl.st_mul,Idl.st_mul,h.exact y (e _ c)]
  · rw [Idl.st_mul]
    by_cases p : y ∈ J.V
    · have q := (Idl.mem_pull ..).mp (Idl.anti h.sub p)
      have s : y ∉ (L.pull t.p).V := fun a => d _ ((Idl.mem_pull ..).mp a) q
      rw [(Idl.one _ _).mp s,one_mul]
      exact j y
    rw [(Idl.one _ _).mp p,mul_one]
    by_cases l : y ∈ (L.pull t.p).V
    · have m := d _ ((Idl.mem_pull ..).mp l)
      have b := h.off (im t.p y) (by rw [(Idl.not_mem _ _).mp m]; exact clean_top)
      rw [Idl.st_pull _ _ rfl,clean_map (t.sm_bij b)]
      exact n _
    · rw [(Idl.not_mem _ _).mp l]
      exact clean_top

end Repair

variable [CharZero k] {I : Idl A.X}

namespace Idl

lemma Active.step (h : I.Active r) :
    ∃ B, ∃ t : Track A B, ∃ K, Repair t I K ∧ K.Rank (r+1) := by
  obtain ⟨J,le,a⟩ := h.residual
  obtain ⟨B,t,l,g,f⟩ := ((Marks.atom 1 I).add 2 J).solve.extra
  rw [Marks.legal_atom] at l
  rw [Marks.after_atom,Marks.bad_atom,Idl.bad_one] at f
  have off x (n : Clean k (I.st x)) : x ∉ t.trace := by
    intro b
    have m := l.trace b
    rw [Idl.bad_one] at m
    obtain ⟨_,-,u⟩ := a x m
    exact u n (g.trace b)
  refine ⟨B,t,t.act 1 I ⊔ t.act 2 J,⟨?_,off,fun y n => ?_⟩,fun y m => ?_⟩
  · rw [l.exact]
    exact (Idl.mul_le _ _).trans le_sup_left
  · have e := (Idl.one _ _).mp (t.off (off _ n))
    have u := Idl.pull_mono le t.p y
    rw [g.exact,Idl.st_mul,Idl.st_pow,e,one_pow,mul_one] at u
    rw [l.exact,st_mul,pow_one,e,mul_one] at u
    rwa [st_sup,l.exact,st_mul,pow_one,e,mul_one,eq_comm,sup_eq_left]

  · have v : y ∈ (t.act 1 I).V := Idl.anti le_sup_left m
    have b : im t.p y ∈ I.V := by
      rw [← Idl.bad_one]
      exact l.bad (by rwa [Idl.bad_one])
    obtain ⟨w,eq,-⟩ := a _ b
    obtain ⟨_,z,c⟩ := t.gen (y:=y) rfl
    rw [Idl.mem,st_sup] at m
    rw [st_sup]
    exact w.gain c (Idl.localize l.exact rfl z)
      (eq ▸ Idl.localize g.exact rfl z)
      m (mt le_vord.mpr (f y v))

end Idl

private lemma repair_rank (n : ℕ) (l : Level (r+n) A.X) (h : I.Rank r) :
    ∃ B, ∃ t : Track A B, ∃ K, Repair t I K ∧ K.Neat := by
  induction n generalizing A r with
  | zero =>
    refine ⟨A,.nil,I,.nil _,fun x => ?_⟩
    by_cases m : x ∈ I.V
    · obtain ⟨a⟩ := h x m
      exact (l x _ a.par).elim
    · rw [(Idl.not_mem _ _).mp m]
      exact clean_top
  | succ n ih =>
    obtain ⟨_,_,s,a,rfl,d⟩ := h.split
    obtain ⟨_,t,_,b,g⟩ := a.step
    rw [show r + n.succ = r + 1 + n by omega] at l
    obtain ⟨_,_,_,c,f⟩ := ih (t.level l) g
    exact ⟨_,_,_,(b.comp c).disjoint f s d⟩

theorem repair (A : Stage k) (I : Idl A.X) :
    ∃ B, ∃ t : Track A B, ∃ K, Repair t I K ∧ K.Neat := by
  obtain ⟨n,l⟩ := exists_level (X:=A.X)
  exact repair_rank n (by rwa [zero_add]) (I.zero_rank)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Resolve
