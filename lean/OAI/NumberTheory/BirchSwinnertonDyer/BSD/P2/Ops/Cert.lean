module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Sparse

/-!
# Thin certificates by stamping

Stamped expression = Laurent polynomial in extra variables ("stamps"),
with coefficients the formal polynomials for evaluation on dictionary
generators and steps. Stamp near formal frequency means: after dividing
stamp `a`'s coefficient by the monomial at `a`, frequencies are bounded.
Hence an expression evaluating to zero **before dropping stamps** gives
a thin certificate: use one local relation per stamp.

For sparse values, take one dictionary generator per nonzero coefficient
(its value divided by the step at this stamp). There is then a matching
formal expression using just these stamps.

-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public noncomputable section

namespace BSD.P2.Ops

open Classical Spectrum AddMonoidAlgebra

variable {d G : Type} {R : Type*}

namespace Dictionary

structure StampedAt (D : Dictionary G R) (M : ℕ)
    (B : Box d) (m : ℕ) (c : ℝ) (l : ℕ)
    (a : Addr d) (p : Poly d G) : Prop where
  bound : p ≠ 0 → pointBox (loc M a) ≤ B
  near : D.Profile M (pointBox (loc M a) + window M m) c l p

def Stamped (D : Dictionary G R) (M : ℕ)
    (B : Box d) (m : ℕ) (c : ℝ) (l : ℕ)
    (P : Laurent d (Poly d G)) : Prop :=
  ∀ a, D.StampedAt M B m c l a (P.coeff a)

variable {D : Dictionary G R} {M m n l l' : ℕ} {B C : Box d} {c c' : ℝ}
  {a b : Addr d} {p q : Poly d G} {P Q : Laurent d (Poly d G)}

namespace StampedAt

lemma zero : D.StampedAt M B m c l a 0 := ⟨by simp, .zero⟩

lemma add (h : D.StampedAt M B m c l a p) (k : D.StampedAt M B m c l a q) :
    D.StampedAt M B m c l a (p+q) := by
  by_cases hp : p = 0
  · simpa [hp]
  exact ⟨fun _ => h.bound hp,h.near.add k.near⟩

lemma neg (h : D.StampedAt M B m c l a p) : D.StampedAt M B m c l a (-p) :=
  ⟨fun hn => h.bound (by simpa using hn),h.near.neg⟩

lemma mul (h : D.StampedAt M B m c l a p) (k : D.StampedAt M C n c' l' b q) :
    D.StampedAt M (B+C) (m+n) (c+c') (l+l') (a+b) (p*q) := by
  constructor
  · intro hn
    rw [loc_add, ← pointBox_add_pointBox]
    exact add_le_add (h.bound (left_ne_zero_of_mul hn)) (k.bound (right_ne_zero_of_mul hn))
  · rw [loc_add,← pointBox_add_pointBox,← window_add,add_add_add_comm]
    exact h.near.mul k.near

end StampedAt

namespace Stamped

lemma zero : D.Stamped M B m c l 0 := fun _ => StampedAt.zero

lemma single (h : D.StampedAt M B m c l a p) :
    D.Stamped M B m c l (single a p) := by
  intro b
  rw [coeff_single, Finsupp.single_apply]
  split
  · subst b; exact h
  · exact StampedAt.zero

lemma add (h : D.Stamped M B m c l P) (k : D.Stamped M B m c l Q) :
    D.Stamped M B m c l (P+Q) := fun a => (h a).add (k a)

lemma sub (h : D.Stamped M B m c l P) (k : D.Stamped M B m c l Q) :
    D.Stamped M B m c l (P-Q) := by rw [sub_eq_add_neg]; exact h.add fun a => (k a).neg

lemma sum {ι : Type*} {s : Finset ι} {p : ι → Laurent d (Poly d G)}
    (h : ∀ i ∈ s, D.Stamped M B m c l (p i)) : D.Stamped M B m c l (∑ i ∈ s, p i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero h

lemma mul (h : D.Stamped M B m c l P) (k : D.Stamped M C n c' l' Q) :
    D.Stamped M (B+C) (m+n) (c+c') (l+l') (P*Q) := by
  intro a
  refine coeff_mul_test _ _ _ StampedAt.zero (fun _ _ => StampedAt.add) ?_
  rintro i _ j _ rfl
  exact (h i).mul (k j)

lemma mono (h : D.Stamped M B m c l P) (hB : B ≤ C) (hm : m ≤ n) (hc : c ≤ c') (hl : l ≤ l') :
    D.Stamped M C n c' l' P :=
  fun a => ⟨fun hn => ((h a).bound hn).trans hB,
    (h a).near.mono (add_le_add le_rfl (window_mono hm)) hc hl⟩

lemma profile (h : D.Stamped M B 0 c l P) : D.Profile M B c l (aug P) := by
  rw [aug_sum]
  exact Profile.sum fun a ha => (h a).near.mono
    (by simpa using (h a).bound (Finsupp.mem_support_iff.mp ha)) le_rfl le_rfl

lemma one : D.Stamped M (d:=d) 0 0 0 0 1 := by
  refine single ⟨fun _ => by simp,?_⟩
  simpa using Profile.one (d:=d) (D:=D) (M:=M)

lemma z (hM : 0 < M) (ha : SmallAddr a 1) :
    D.Stamped M (window M 1) 1 0 0 (Laurent.z a) := by
  refine single ⟨fun _ => (loc_le_window hM).mpr ha,Profile.one.mono ?_ le_rfl le_rfl⟩
  have := add_le_add (le_refl (pointBox (loc M a))) ((loc_le_window hM).mpr ha.neg)
  simpa [loc_neg] using this

end Stamped

variable [CommRing R] [Algebra ℚ R] {f : Filtration d R} {s : Step f M}

lemma Stamped.thin (h : D.Stamped M B m c 1 P)
    (he : through (D.eval s).toRingHom P = 0)
    (hM : 0 < M) (hc : c ≤ n) (hm : m ≤ n) (hb : B ≤ window M (n*M)) :
    aug P ∈ D.thin s n := by
  rw [aug_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  let L := Poly.z (-a) * P.coeff a
  have hs : D.Profile M (window M m) c 1 L := by
    have hp := (Profile.z (-a)).mul (h a).near
    simpa [← add_assoc,loc_neg] using hp
  refine Submodule.subset_span ⟨a,L,?_, (loc_le_window hM).mp
    (((h a).bound (Finsupp.mem_support_iff.mp ha)).trans hb),?_,
    hs.degree hc,hs.support hM (window_mono hm),hs.linear⟩
  · have : (Poly.z a : Poly d G) * Poly.z (-a) = 1 := by
      rw [Poly.z,Poly.z,single_mul_single,Prod.mk_add_mk,add_neg_cancel,zero_add,one_mul]; rfl
    rw [show L = _ * _ from rfl, ← mul_assoc,this, one_mul]
  · have he' : D.eval s (P.coeff a) = 0 := by
      change (D.eval s).toRingHom _ = _
      rw [← through_coeff, he]; rfl
    rw [show L = _ * _ from rfl,map_mul,he',mul_zero]

end Dictionary

variable [CommRing R] [Algebra ℚ R] {f : Filtration d R}
  {D : Finset d} {M m : ℕ} {B : Box d} {L : Laurent d R}

def Step.source (s : Step f M) (L : Laurent d R) (a : Addr d) :=
  s.z (-a) * L.coeff a

/-- Stamped expression (junk value if dictionary too small). -/
def Dictionary.score (F : Dictionary G R) (s : Step f M) (l : ℕ)
    (L : Laurent d R) : Laurent d (Poly d G) :=
  ∑ a ∈ L.coeff.support, single a
    (Poly.z a * F.letter d (s.source L a) l)

lemma Sparse.stamped (h : Sparse f M D B m L)
    (s : Step f M) (F : Dictionary G R) (l : ℕ) :
    F.Stamped M (B + window M m) 0 1 l (F.score s l L) := by
  refine Dictionary.Stamped.sum (fun a ha => Dictionary.Stamped.single
    ⟨fun _ => (h a).freq (Finsupp.mem_support_iff.mp ha), ?_⟩)
  simpa using (Dictionary.Profile.z a).mul
    (F.letter_profile (d:=d) (s.source L a) l M)

/-- Coefficient generators suffice to realize the stamp. -/
lemma Sparse.offer (h : Sparse f M D B m L) (s : Step f M) (l)
    {b c : ℕ} (h₀ : l = 0 → L.coeff.support.card ≤ b)
    (h₁ : l ≠ 0 → L.coeff.support.card ≤ c) :
    Offer f M b c m (fun _ F =>
      through (F.eval s).toRingHom (F.score s l L) = L) := by
  have hx a : f.Has (s.source L a) (window M m) := by
    simpa [Step.source, ← add_assoc, loc_neg] using (s.has_z (-a)).mul (h a).near
  have get : Offer f M b c m (fun _ F =>
      ∀ a ∈ L.coeff.support, F.Carries (s.source L a) l) := by
    by_cases hl : l = 0
    · subst l
      refine (Offer.card (fun a _ => Offer.basic (hx a))).mono ?_ (by simp) le_rfl
      simpa using h₀ rfl
    · refine (Offer.card (fun a _ => (Offer.extra (hx a)).mp
        (fun _ _ hc => hc.mono (show 1 ≤ l by omega)))).mono (by simp) ?_ le_rfl
      simpa using h₁ hl
  refine get.mp fun _ F hb => ?_
  rw [Dictionary.score,map_sum]
  refine Eq.trans ?_ (laurent_sum _)
  refine Finset.sum_congr rfl (fun a ha => ?_)
  rw [through_single,AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, map_mul,
    Dictionary.eval_z,(hb a ha).eval_letter]
  simp [Step.source,← mul_assoc,← Step.z_add]

/-- Cost O(N) basic and O(N^k) extra generators, uniform implied constant. -/
def Band (f : Filtration d R) (k : ℕ)
    (p : ℕ → ℕ → ∀ G : Type, Dictionary G R → Prop) : Prop :=
  ∃ c, ∀ N, 0 < N → Offer f N (c*N) (c*N^k) c
    (fun G F => ∀ n ≥ c, p N n G F)

namespace Band

variable {k : ℕ} {p q : ℕ → ℕ → ∀ G : Type, Dictionary G R → Prop}

lemma take (h : Band f k p) :
    ∃ c, ∀ N, 0 < N → Offer f N (c*N) (c*N^k) c (p N c) :=
  let ⟨c,hc⟩ := h
  ⟨c,fun N hN => (hc N hN).mp fun _ _ hp => hp c le_rfl⟩

lemma and (h : Band f k p) (h' : Band f k q) :
    Band f k (fun N n G F => p N n G F ∧ q N n G F) := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := h'
  have la : a ≤ a+b := by omega
  have lb : b ≤ a+b := by omega
  refine ⟨a+b,fun N hN => ?_⟩
  rw [add_mul, add_mul]
  exact (((ha N hN).mono le_rfl le_rfl la).and ((hb N hN).mono le_rfl le_rfl lb)).mp
    fun _ _ h n hn => ⟨h.1 n (la.trans hn),h.2 n (lb.trans hn)⟩

lemma floor (c : ℕ) : Band f k (fun _ n _ _ => c ≤ n) :=
  ⟨c,fun _ _ => .pure (fun _ _ _ => id)⟩

lemma mp (h : Band f k p)
    (g : ∀ N, 0 < N → ∀ n G F, p N n G F → q N n G F) :
    Band f k q :=
  let ⟨c,hc⟩ := h
  ⟨c,fun N hN => (hc N hN).mp fun G F hp n hn => g N hN n G F (hp n hn)⟩

lemma finset {ι : Type*} {p : ι → ℕ → ℕ → ∀ G : Type, Dictionary G R → Prop}
    {s : Finset ι} (h : ∀ i ∈ s, Band f k (p i)) :
    Band f k (fun N n G F => ∀ i ∈ s, p i N n G F) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, fun _ _ => .pure (by simp)⟩
  | @insert i s _ ih =>
    refine ((h i (Finset.mem_insert_self ..)).and
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))).mp ?_
    intro N hN n G F hp j hj
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact hp.1
    · exact hp.2 j hj

lemma score [Finite d] {l : ℕ} {L : ℕ → Laurent d R}
    (s : ∀ N, Step f N)
    (h : ∀ N, 0 < N → Sparse f N D B m (L N))
    (h₀ : l = 0 → D.card ≤ 1) (hk : D.card ≤ k) :
    Band f k (fun N _ _ F =>
      through (F.eval (s N)).toRingHom (F.score (s N) l (L N)) = L N) := by
  obtain ⟨c,hc⟩ := B.exists_le_ball
  let t := 2*(c+m)+1
  let r := max (t^D.card) m
  refine ⟨r,fun N hN => ?_⟩
  have bound (p : ℕ) (hp : D.card ≤ p) : (L N).coeff.support.card ≤ r * N^p := by
    rw [← window_mul hN] at hc
    refine ((h N hN).card_support hN hc).trans ?_
    have : 2*(c*N+m)+1 ≤ t*N := by
      have : m ≤ m*N := Nat.le_mul_of_pos_right _ hN
      unfold t
      rw [add_mul,mul_assoc,add_mul,one_mul]
      omega
    refine (Nat.pow_le_pow_left this _).trans ?_
    rw [mul_pow]
    exact Nat.mul_le_mul (le_max_left _ _) (Nat.pow_le_pow_right hN hp)
  refine (((h N hN).offer (s N) l ?_ (fun _ => bound k hk)).mono le_rfl le_rfl
    (le_max_right _ _)).mp (fun _ _ h _ _ => h)
  intro e
  simpa using bound 1 (h₀ e)

end Band
end BSD.P2.Ops
end


@[expose] public noncomputable section

namespace BSD.P2.Ops

open Classical Spectrum MvPolynomial

variable {d G : Type} {R : Type*} [CommRing R] [Algebra ℚ R]
variable {f : Filtration d R}

def Clean (L : Laurent d R) : Prop := L = 0 ∨ ∃ j, reAddr (row j) L = 0

omit [Algebra ℚ R] in
lemma Clean.zero {L : Laurent d R} (h : Clean L) : aug L = 0 := by
  rcases h with rfl | ⟨j,h⟩
  · exact map_zero _
  have : aug (reAddr (row j) L) = aug L := by
    rw [← laurent_sum L]
    simp [reAddr_single]
  rw [← this, h, map_zero]

lemma Clean.primitive [Fintype d] {D N B m} {L : Laurent d R}
    (h : Clean L) (hN : 0 < N) (hs : Sparse f N D B m L) :
    ∃ a P, SmallAddr a 1 ∧ Sparse f N D B m P ∧ L = (1 - Laurent.z a) * P := by

  rcases h with rfl | ⟨j,h⟩
  · exact ⟨0,0,smallAddr_zero,.zero,by simp⟩
  obtain ⟨P,hp,he⟩ := hs.primitive hN h
  exact ⟨_,P,(dir_small j).neg,hp,he⟩

lemma transport_eq {σ S : Type*} [CommRing S] [Algebra ℚ S]
    {g : σ → R} {g' : σ → S}
    (u : R →+* S) {p : MvPolynomial σ ℚ} (h : ∀ v ∈ p.vars, u (g v) = g' v) :
    u (aeval g p) = aeval g' p := by
  refine hom_congr_vars (f₁ := u.comp (aeval g).toRingHom) (f₂ := (aeval g').toRingHom)
    (Subsingleton.elim _ _) ?_ (rfl (a:=p))
  intro i hi _
  simpa using h i hi

namespace Riff

structure Track (r : Riff d) (f : Filtration d R) (N : ℕ)
    (L : r.Letter → Laurent d R) : Prop where
  sparse (v) : Sparse f N (r.slots v) (r.shift v) 2 (L v)
  clean {D p} : r.eqn D p → Clean (aeval L p)

lemma Track.rel {r : Riff d} {N : ℕ} {L}
    (h : r.Track f N L) (e : r.presentation.EqIdx) :
    aeval (fun v => aug (L v)) (r.presentation.rel e) = 0 :=
  (transport_eq (g:=L) aug (fun _ _ => rfl)).symm.trans (h.clean e.2.property).zero

def cost (r : Riff d) (v : r.Letter) : ℕ := if v ∈ r.soft then 0 else 1

def Song (r : Riff d) (f : Filtration d R)
    (L : ℕ → r.Letter → Laurent d R) : Prop :=
  ∀ N, 0 < N → r.Track f N (L N)

variable {r : Riff d} {L : ℕ → r.Letter → Laurent d R}

def script {N} (r : Riff d) (s : Step f N) (L : r.Letter → Laurent d R)
    (F : Dictionary G R) (v : r.Letter) : Laurent d (Poly d G) :=
  F.score s (r.cost v) (L v)

def lyrics {N} (r : Riff d) (s : Step f N) (L : r.Letter → Laurent d R)
    (F : Dictionary G R) (v : r.Letter) : Poly d G :=
  aug (r.script s L F v)

lemma Track.profile {N} {L : r.Letter → Laurent d R} (h : r.Track f N L)
    (s : Step f N) (F : Dictionary G R) (v) {n : ℕ} (hn : 2 ≤ n) :
    F.Profile N (r.shift v + window N n) n 1 (r.lyrics s L F v) ∧
    (v ∈ r.soft → (r.lyrics s L F v).LinearLE F.basic 0) := by
  have hp := ((h.sparse v).stamped s F (r.cost v)).profile
  refine ⟨hp.mono (add_le_add le_rfl (window_mono hn)) ?_ ?_, ?_⟩
  · exact_mod_cast (show 1 ≤ n by omega)
  · unfold cost; split <;> simp
  · intro hv; simpa only [cost, _root_.ite_eq_left hv, lyrics, script] using hp.linear

namespace Song

variable (h : r.Song f L) (s : ∀ N, Step f N)
include h

lemma uniform {D} {p : MvPolynomial r.Letter ℚ} {l : ℕ}
    (hp : Form r.soft (fun v => r.slots v ⊆ D) l p) :
    ∃ B m c, ∀ N, 0 < N →
      Sparse f N D B m (aeval (L N) p) ∧
      ∀ G (F : Dictionary G R), F.Stamped N (B + window N m) 0 c l
        (aeval (r.script (s N) (L N) F) p) := by
  induction hp with
  | zero =>
    exact ⟨0,0,0, fun _ _ =>
      ⟨by rw [map_zero]; exact .zero, fun _ _ => by rw [map_zero]; exact .zero⟩⟩
  | one =>
    refine ⟨0,0,0, fun _ _ =>
      ⟨by rw [map_one]; exact .one, fun _ _ => ?_⟩⟩
    rw [map_one, window_zero, zero_add]
    exact Dictionary.Stamped.one.mono le_rfl le_rfl le_rfl (Nat.zero_le _)
  | X v hv hl =>
    refine ⟨r.shift v,2,1, fun N hN => ?_⟩
    simp only [aeval_X]
    refine ⟨((h N hN).sparse v).mono hv le_rfl le_rfl,fun _ F => ?_⟩
    refine (((h N hN).sparse v).stamped (s N) F (r.cost v)).mono le_rfl le_rfl le_rfl ?_
    unfold cost
    split
    · exact Nat.zero_le _
    · exact Nat.one_le_iff_ne_zero.mpr (mt hl (by assumption))
  | sub _ _ ha hb =>
    obtain ⟨B,m,c,ha⟩ := ha
    obtain ⟨C,n,c',hb⟩ := hb
    refine ⟨B ⊔ C,max m n,max c c', fun N hN => ?_⟩
    simp only [map_sub]
    obtain ⟨ha,ha'⟩ := ha N hN
    obtain ⟨hb,hb'⟩ := hb N hN
    refine ⟨(ha.mono le_rfl le_sup_left (le_max_left ..)).sub
      (hb.mono le_rfl le_sup_right (le_max_right ..)),fun G F => ?_⟩
    exact ((ha' G F).mono (add_le_add le_sup_left (window_mono (le_max_left ..)))
      le_rfl (le_max_left ..) le_rfl).sub
      ((hb' G F).mono (add_le_add le_sup_right (window_mono (le_max_right ..)))
        le_rfl (le_max_right ..) le_rfl)
  | mul _ _ hk ha hb =>
    obtain ⟨B,m,c,ha⟩ := ha
    obtain ⟨C,n,c',hb⟩ := hb
    refine ⟨B+C,m+n,c+c', fun N hN => ?_⟩
    simp only [map_mul]
    refine ⟨(ha N hN).1.mul (hb N hN).1,fun G F => ?_⟩
    rw [← window_add, add_add_add_comm]
    exact (((ha N hN).2 G F).mul ((hb N hN).2 G F)).mono le_rfl le_rfl le_rfl hk

variable [Fintype d] {k : ℕ}

lemma letters (S : Finset r.Letter) (hk : ∀ v ∈ S, (r.slots v).card ≤ k) :
    Band f k (fun N _ _ F => ∀ v ∈ S, through (F.eval (s N)).toRingHom
      (r.script (s N) (L N) F v) = L N v) := by
  refine Band.finset fun v hv => Band.score s
    (fun N hN => (h N hN).sparse v) ?_ (hk v hv)
  intro hl
  exact r.slim (by simpa [cost] using hl)

lemma cert {D p} (e : r.eqn D p) (hk : D.card ≤ k) :
    Band f k (fun N n _ F =>
      aeval (r.lyrics (s N) (L N) F) p ∈ F.thin (s N) n) := by
  obtain ⟨B,m,c,u⟩ := h.uniform s (r.shape e)
  have prim (N) : ∃ a P, 0 < N →
      SmallAddr a 1 ∧ Sparse f N D B m P ∧
      aeval (L N) p = (1 - Laurent.z a) * P := by
    by_cases hN : 0 < N
    · obtain ⟨a,P,hP⟩ := ((h N hN).clean e).primitive hN (u N hN).1
      exact ⟨a,P, fun _ => hP⟩
    · exact ⟨0,0,fun hn => (hN hn).elim⟩
  choose a P hp using prim
  have fee := Band.score (l:=1) s (fun N hN => (hp N hN).2.1) (by simp) hk
  have atoms := h.letters s p.vars fun v hv =>
    (Finset.card_le_card ((r.shape e).vars v hv)).trans hk
  obtain ⟨b,hb⟩ := B.exists_le_ball
  obtain ⟨t,ht⟩ := exists_nat_gt c
  refine ((atoms.and fee).and (Band.floor (b+t+m+1))).mp ?_
  rintro N hN n G F ⟨⟨hv,hf⟩,hn⟩
  obtain ⟨ha,hP,he⟩ := hp N hN
  let J := aeval (r.script (s N) (L N) F) p -
    (1 - Laurent.z (a N)) * F.score (s N) 1 (P N)
  have haug : aug J = aeval (r.lyrics (s N) (L N) F) p := by
    simp only [J,Laurent.z,map_sub,map_mul,map_one,aug_single,sub_self,zero_mul,sub_zero]
    refine transport_eq (g := r.script (s N) (L N) F) (g' := r.lyrics (s N) (L N) F) aug ?_
    exact fun _ _ => rfl
  have hzero : through (F.eval (s N)).toRingHom J = 0 := by
    simp only [J,map_sub,transport_eq _ hv,map_mul,map_one,hf,Laurent.z,
      through_single,he,sub_self]
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hJ : F.Stamped N (B + window N (m+1)) 1 n 1 J := by
    refine (((u N hN).2 G F).mono
      (add_le_add le_rfl (window_mono (Nat.le_succ m))) (by simp)
      (ht.le.trans (by exact_mod_cast (show t ≤ n by omega))) le_rfl).sub ?_
    have hz : F.Stamped N (window N 1) 1 0 0 (1 - Laurent.z (a N)) :=
      (Dictionary.Stamped.z hN smallAddr_zero).sub (Dictionary.Stamped.z hN ha)
    refine (hz.mul (hP.stamped _ _ _)).mono ?_ le_rfl (by simpa using h1) le_rfl
    rw [Nat.succ_eq_add_one, ← window_add, add_comm, add_assoc]
  rw [← haug]
  refine hJ.thin hzero hN le_rfl (by omega) ?_
  rw [← window_mul hN] at hb
  refine (add_le_add hb le_rfl).trans ?_
  rw [window_add]
  apply window_mono
  calc
    b*N + (m+1) ≤ b*N + (m+1)*N :=
      by have := Nat.le_mul_of_pos_right (m+1) hN; omega
    _ ≤ n*N := by rw [←add_mul]; exact Nat.mul_le_mul_right _ (by omega)

lemma batch_rank (S : Finset r.Letter) (E : Finset r.presentation.EqIdx)
    (hk : ∀ v ∈ S, (r.slots v).card ≤ k)
    (he : ∀ e ∈ E, e.1.card ≤ k) :
    Band f k (fun N n _ F =>
      (∀ v ∈ S, F.eval (s N) (r.lyrics (s N) (L N) F v) = aug (L N v) ∧
        F.Profile N (r.shift v + window N n) n 1 (r.lyrics (s N) (L N) F v) ∧
        (v ∈ r.soft → (r.lyrics (s N) (L N) F v).LinearLE F.basic 0)) ∧
      ∀ e ∈ E, aeval (r.lyrics (s N) (L N) F) (r.presentation.rel e) ∈ F.thin (s N) n) := by
  refine .and (((h.letters s S hk).and (Band.floor 2)).mp ?_)
    (Band.finset fun e h' => h.cert s e.2.property (he e h'))
  rintro N hN n G F ⟨ha,h₂⟩ v hv
  refine ⟨?_,(h N hN).profile _ _ _ h₂⟩
  rw [← ha v hv, aug_through]
  rfl

lemma batch : Letterbox r.presentation r.soft s (fun N v => aug (L N v)) := by
  intro S E
  obtain ⟨c,b⟩ := (h.batch_rank s S E (fun v _ => r.card v)
    (fun e _ => r.bound e.2.property)).take
  exact ⟨c,fun N hN => (b N hN).mp (fun _ _ h => ⟨_,h⟩)⟩

end Song
end Riff
end BSD.P2.Ops

end
end OAI.NumberTheory.BirchSwinnertonDyer
