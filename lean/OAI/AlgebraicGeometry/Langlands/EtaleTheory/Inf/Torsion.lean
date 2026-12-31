module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf.EtaleAPI
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Coeff.Fiber

/-! # Isogenies of coefficients -/

@[expose] public section

noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf

def Dimmed (p : ℕ) (M : Ab) : Prop :=
  ∀ x : M, ∃ k : ℕ, p^k • x = 0

def Faint (p : ℕ) (C : Cx) : Prop :=
  ∀ i, Dimmed p (C.H i)

variable {p : ℕ}

lemma Dimmed.sub {M N : Ab} (f : M →+ N) (hi : Function.Injective f)
    (h : Dimmed p N) : Dimmed p M := by
  intro x
  obtain ⟨k,hk⟩ := h (f x)
  exact ⟨k,hi (by rw [map_nsmul,hk,map_zero])⟩

lemma Dimmed.ext {M N P : Ab} {f : M →+ N} {g : N →+ P}
    (e : Function.Exact f g) (ha : Dimmed p M) (hc : Dimmed p P) : Dimmed p N := by
  intro x
  obtain ⟨k,hk⟩ := hc (g x)
  obtain ⟨y,hy⟩ := (e (p^k • x)).mp (by rw [map_nsmul,hk])
  obtain ⟨j,hj⟩ := ha y
  exact ⟨j+k,by rw [pow_add,mul_smul,←hy,←map_nsmul,hj,map_zero]⟩

lemma faint_total {B : Bix} (h : ∀ j, Faint p (B.col j)) :
    Faint p B.total := by
  intro i
  induction i generalizing B with
  | zero =>
    exact Dimmed.ext (B.tail_ses.exact_middle _) (fun _ ↦ ⟨0, Subsingleton.elim ..⟩) (h 0 _)
  | succ i ih =>
    exact Dimmed.ext (B.tail_ses.exact_middle _)
      (Dimmed.sub _ (B.tail.total.unshiftH_bijective i).1 (ih (B:=B.tail) fun j ↦ h (j+1))) (h 0 _)

lemma dimmed_pi {I : Type 1} [Finite I] {M : I → Ab} (h : ∀ i, Dimmed p (M i)) :
    Dimmed p (.of (∀ i, M i)) := by
  intro x
  choose k hk using fun i ↦ h i (x i)
  obtain ⟨n,hn⟩ := (Set.finite_range k).bddAbove
  refine ⟨n, funext fun i ↦ ?_⟩
  change p^n • (x i) = 0
  have le : k i ≤ n := hn ⟨i,rfl⟩
  rw [← Nat.sub_add_cancel le,pow_add,mul_smul,hk,smul_zero]

lemma faint_desc {X : Spc} {U : Family X} [Finite U.I] {A : Coeff X} (d : A.Desc U)
    (h : ∀ n (w : U.Word (n+1)), Faint p (A.val (U.base w))) :
    Faint p A.Ob := by
  have ht : Faint p (A.cech U).total :=
    faint_total fun n i ↦ Dimmed.sub _ (Cx.Pi.H_bijective i).1 (dimmed_pi fun w ↦ h n w i)
  exact fun i ↦ Dimmed.sub _ (d i).1 (ht i)

variable {A B C A' B' C' : Cx}

def Isogeny (p : ℕ) (f : A.Hom B) : Prop :=
  ∀ i, Inverting p (f.H i)

lemma isogeny_iff (f : A.Hom B) :
    Isogeny p f ↔ Faint p f.fiber := by
  constructor
  · intro h i x
    obtain ⟨k,hk⟩ := (h i).inj _ ((f.exact_out i).apply_apply_eq_zero x)
    rw [← map_nsmul] at hk
    cases i with
    | zero => exact ⟨k, f.out_injective (hk.trans (map_zero _).symm)⟩
    | succ i =>
      obtain ⟨y,hy⟩ := (f.exact_fiber i _).mp hk
      obtain ⟨n,hn⟩ := (h i).surj y
      exact ⟨n+k, by rw [pow_add,mul_smul,←hy,←map_nsmul]; exact (f.exact_loop i _).mpr hn⟩
  · intro h i
    constructor
    · intro x hx
      obtain ⟨y,rfl⟩ := (f.exact_out i x).mp hx
      obtain ⟨k,hk⟩ := h i y
      exact ⟨k,by rw [←map_nsmul,hk,map_zero]⟩
    · intro y
      obtain ⟨k,hk⟩ := h _ (f.loop i y)
      exact ⟨k, (f.exact_loop i _).mp (by rw [map_nsmul,hk])⟩

private lemma pair {P Q R P' Q' R' : Ab} {f : P →+ Q} {g : Q →+ R}
    {u : P' →+ Q'} {v : Q' →+ R'}
    (s : ShortExact f g) (t : ShortExact u v) :
    ShortExact (f.prodMap u) (g.prodMap v) where
  inj _ _ h := Prod.ext (s.inj (congrArg Prod.fst h)) (t.inj (congrArg Prod.snd h))
  exact y := by
    constructor
    · intro h
      obtain ⟨x,e⟩ := (s.exact y.1).mp (congrArg Prod.fst h)
      obtain ⟨z,i⟩ := (t.exact y.2).mp (congrArg Prod.snd h)
      exact ⟨(x,z),Prod.ext e i⟩
    · rintro ⟨x,rfl⟩
      exact Prod.ext (s.exact.apply_apply_eq_zero _) (t.exact.apply_apply_eq_zero _)
  surj y := by
    obtain ⟨x,e⟩ := s.surj y.1
    obtain ⟨z,i⟩ := t.surj y.2
    exact ⟨(x,z),Prod.ext e i⟩

lemma isogeny_ext {f : A.Hom B} {g : B.Hom C} {u : A'.Hom B'} {v : B'.Hom C'}
    {a : A.Hom A'} {b : B.Hom B'} {c : C.Hom C'}
    (s : Cx.SES f g) (t : Cx.SES u v)
    (e : ∀ i x, b.f i (f.f i x) = u.f i (a.f i x))
    (d : ∀ i x, c.f i (g.f i x) = v.f i (b.f i x))
    (ha : Isogeny p a) (hc : Isogeny p c) : Isogeny p b := by
  rw [isogeny_iff] at ha hc ⊢
  have T : Cx.SES u.shift v.shift := by
    intro i; cases i
    · exact ⟨fun _ _ _ ↦ rfl, fun _ ↦ ⟨fun _ ↦ ⟨0,rfl⟩,fun _ ↦ rfl⟩, fun _ ↦ ⟨0,rfl⟩⟩
    · exact t _
  have S : Cx.SES (a.mapFiber b f u e) (b.mapFiber c g v d) :=
    fun i ↦ pair (s i) (T i)
  exact fun i ↦ Dimmed.ext (S.exact_middle i) (ha i) (hc i)

variable {P Q R : Ab} {f : P →+ Q} {g : Q →+ R}

lemma Inverting.comp_right (h : Inverting p f) (hg : Function.Bijective g) :
    Inverting p (g.comp f) where
  inj x e := h.inj x (hg.1 (e.trans (map_zero g).symm))
  surj y := by
    obtain ⟨y,rfl⟩ := hg.2 y
    obtain ⟨n,x,hx⟩ := h.surj y
    exact ⟨n,x,by rw [AddMonoidHom.comp_apply,hx,map_nsmul]⟩

lemma Inverting.of_left (h : Inverting p (g.comp f)) (hf : Function.Bijective f) :
    Inverting p g where
  inj x e := by
    obtain ⟨x,rfl⟩ := hf.2 x
    obtain ⟨n,hn⟩ := h.inj x e
    exact ⟨n,by rw [← map_nsmul,hn,map_zero]⟩
  surj y := by
    obtain ⟨n,x,hx⟩ := h.surj y
    exact ⟨n,f x,hx⟩

lemma Inverting.of_right (h : Inverting p (g.comp f)) (hg : Function.Bijective g) :
    Inverting p f where
  inj x e := h.inj x (by rw [AddMonoidHom.comp_apply,e,map_zero])
  surj y := by
    obtain ⟨n,x,hx⟩ := h.surj (g y)
    exact ⟨n,x,hg.1 (by rw [map_nsmul]; exact hx)⟩

lemma iso_square {f : A.Hom B} {f' : A'.Hom B'} {a : A.Hom A'} {b : B.Hom B'}
    (e : b.comp f = f'.comp a) (ha : a.QI) (hb : b.QI)
    (h : Isogeny p f) : Isogeny p f' := by
  intro i
  apply Inverting.of_left _ (ha i)
  rw [← Cx.Hom.comp_H,← e,Cx.Hom.comp_H]
  exact (h i).comp_right (hb i)

lemma iso_post {f : A.Hom B} {g : B.Hom C} (hg : g.QI) :
    Isogeny p (g.comp f) ↔ Isogeny p f := by
  unfold Isogeny
  simp only [Cx.Hom.comp_H]
  exact forall_congr' fun i ↦ ⟨fun h ↦ h.of_right (hg i),fun h ↦ h.comp_right (hg i)⟩

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf
