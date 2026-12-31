module

public import OAI.NumberTheory.Langlands.BZ.HopfTheory
public import OAI.NumberTheory.Langlands.BZ.SupportTheory
import OAI.NumberTheory.Langlands.BZ.Cuts
import OAI.NumberTheory.Langlands.BZ.LetterBasic
import OAI.NumberTheory.Langlands.BZ.Central
import OAI.NumberTheory.Langlands.BZ.ProductTwist

/-!
# Cuspidal support via the positive Grothendieck structure

Every irreducible embeds in an induction from letters. By
supercuspidality, a cuspidal can occur in such an induction only
trivially. For noncuspidals, a nontrivial cut splits any proposed
support into supports for the two factors. Thus support is unique
by induction.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BZ

variable {K : Type} [NontriviallyNormedField K]

namespace Irr

@[elab_as_elim]
lemma rankInduction {p : Irr K → Prop} (x : Irr K)
    (step : ∀ x, (∀ y : Irr K, y.rank < x.rank → p y) → p x) : p x :=
  (measure rank).wf.induction x step

variable [LocalFld K] [IsUltrametricDist K] {x y z : Irr K}

omit [LocalFld K] [IsUltrametricDist K] in
lemma Occurs.central_eq {n : ℕ} {π : SmRep (MGL n K)}
    (hx : x.Occurs π) {χ : LocalChar K} (hc : HasCentral π χ) :
    x.central = χ := by
  obtain ⟨rfl,h⟩ := hx
  exact x.central_eq (hc.of_subquotient h)

variable [HopfTheory K]

lemma not_cuspidal_cross (h : x ∈ y.cross z) (hy : 0 < y.rank) (hz : 0 < z.rank) :
    ¬ Cuspidal x.rep := by
  intro hc
  have e := (rank_cross h).symm
  obtain ⟨_,h⟩ := ((prod_prodAt e y.rep z.rep).occurs_iff x).mp (mem_cross.mp h)
  exact BasicTheory.not_subquotient_ind x.irred hc e hy hz (y.rep.outer z.rep) h

lemma exists_lies_pair (hc : ¬ Cuspidal x.rep) :
    ∃ y z, x.Lies [y,z] ∧ 0 < y.rank ∧ 0 < z.rank := by
  obtain ⟨a,b,e,ha,hb,σ,τ,hs,ht,f,hf⟩ := BasicTheory.embeds_prod x.irred hc
  refine ⟨ofRep σ, ofRep τ, lies_pair.mpr ?_, ha, hb⟩
  exact (((HIso.prod (HIso.ofRep hs) (HIso.ofRep ht)).trans
    (prod_prodAt e σ τ)).embeds_iff x).mpr ⟨rfl,f,hf⟩

lemma exists_lies_letters (x : Irr K) : ∃ l : List (Letter K), x.Lies (l.map Letter.toIrr) := by
  induction x using rankInduction with
  | step x ih =>
    by_cases hc : Cuspidal x.rep
    · rcases Nat.eq_zero_or_pos x.rank with h|h
      · exact ⟨[],lies_nil.mpr (eq_one_of_rank_zero h)⟩
      · obtain ⟨a,rfl⟩ := x.exists_letter h hc
        exact ⟨[a],lies_singleton.mpr rfl⟩
    · obtain ⟨y,z,h,hy,hz⟩ := exists_lies_pair hc
      have e := rank_cuts h.cut_pair
      obtain ⟨l,hl⟩ := ih y (by omega)
      obtain ⟨k,hk⟩ := ih z (by omega)
      exact ⟨l ++ k, List.map_append .. ▸ h.append hl hk⟩

variable {l : List (Letter K)} {m n : Multiset (Letter K)}

lemma has_of_mem (h : x ∈ packet (l.map Letter.toIrr)) :
    x.HasSupport ↑l := ⟨l,rfl,mem_packet.mp h⟩

lemma in_letters_iff : x ∈ packet (l.map Letter.toIrr) ↔ x.HasSupport ↑l := by
  refine ⟨has_of_mem, ?_⟩
  rintro ⟨k,h,hx⟩
  rw [← packet_perm ((Multiset.coe_eq_coe.mp h).map Letter.toIrr)]
  exact mem_packet.mpr hx

lemma has_one : (1 : Irr K).HasSupport 0 := has_of_mem (l := []) (by simp)
lemma has_letter (a : Letter K) : a.toIrr.HasSupport {a} := has_of_mem (l := [a]) (by simp)

lemma HasSupport.cross (hx : x.HasSupport m) (hy : y.HasSupport n) (hz : z ∈ x.cross y) :
    z.HasSupport (m+n) := by
  obtain ⟨l,rfl,hl⟩ := hx
  obtain ⟨k,rfl,hk⟩ := hy
  rw [Multiset.coe_add, ← in_letters_iff, List.map_append, mem_packet_append]
  exact ⟨x,mem_packet.mpr hl,y,mem_packet.mpr hk,hz⟩

lemma HasSupport.cut (hx : x.HasSupport m) (hc : (y,z) ∈ x.cuts) :
    ∃ m₁ m₂, y.HasSupport m₁ ∧ z.HasSupport m₂ ∧ m₁ + m₂ = m := by
  obtain ⟨l,rfl,hx⟩ := hx
  rw [← mem_packet] at hx
  induction l generalizing x y z with
  | nil =>
    simp only [List.map_nil, packet_nil, Multiset.mem_singleton] at hx
    subst x
    simp only [cuts_one, Multiset.mem_singleton, Prod.mk.injEq] at hc
    obtain ⟨rfl,rfl⟩ := hc
    exact ⟨_,_,has_one,has_one,zero_add _⟩
  | cons a l ih =>
    rw [List.map_cons] at hx
    obtain ⟨v,hv,⟨u,w⟩,huw,⟨i,j⟩,hij,hy,hz⟩ := cut_packet_cons hx hc
    obtain ⟨m,n,hi,hj,e⟩ := ih hij hv
    rw [show (↑(a::l) : Multiset _) = a ::ₘ ↑l from rfl, ← e, ← Multiset.singleton_add]
    rw [cuts_cusp a.cuspidal a.pos, Multiset.mem_add, Multiset.mem_singleton,
      Multiset.mem_singleton, Prod.mk.injEq, Prod.mk.injEq] at huw
    rcases huw with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨_,_,(has_letter a).cross hi hy,has_one.cross hj hz, by rw [zero_add,add_assoc]⟩
    · exact ⟨_,_,has_one.cross hi hy,(has_letter a).cross hj hz,
        by rw [zero_add,add_left_comm]⟩

lemma HasSupport.of_cusp (hx : x.HasSupport m) (hc : Cuspidal x.rep) :
    x = 1 ∧ m = 0 ∨ ∃ a : Letter K, x = a.toIrr ∧ m = {a} := by
  obtain ⟨l,rfl,hx⟩ := hx
  rw [← mem_packet] at hx
  match l with
  | [] =>
    simp at hx
    exact .inl ⟨hx,rfl⟩
  | [a] =>
    simp at hx
    exact .inr ⟨a,hx,rfl⟩
  | a::b::l =>
    rw [List.map_cons, List.map_cons, mem_packet_cons] at hx
    obtain ⟨y,hy,h⟩ := hx
    exact (not_cuspidal_cross h a.pos
      (by rw [rank_packet hy,totalRank_cons]; exact Nat.add_pos_left b.pos _) hc).elim

lemma HasSupport.unique (hm : x.HasSupport m) (hn : x.HasSupport n) : m = n := by
  induction x using rankInduction generalizing m n with
  | step x ih =>
    by_cases hc : Cuspidal x.rep
    · have h (a : Letter K) : a.toIrr ≠ 1 := fun he => (Nat.ne_of_gt a.pos) (congrArg rank he)
      rcases hm.of_cusp hc with ⟨h₁,rfl⟩|⟨a,h₁,rfl⟩ <;>
        rcases hn.of_cusp hc with ⟨h₂,rfl⟩|⟨b,h₂,rfl⟩
      · rfl
      · exact (h b (h₂.symm.trans h₁)).elim
      · exact (h a (h₁.symm.trans h₂)).elim
      · rw [Letter.toIrr_injective (h₁.symm.trans h₂)]
    · obtain ⟨y,z,hc,hy,hz⟩ := not_cuspidal_iff.mp hc
      have := rank_cuts hc
      obtain ⟨_,_,hm₁,hm₂,rfl⟩ := hm.cut hc
      obtain ⟨_,_,hn₁,hn₂,rfl⟩ := hn.cut hc
      rw [ih _ (by omega) hm₁ hn₁, ih _ (by omega) hm₂ hn₂]

lemma support_spec' (x : Irr K) : x.HasSupport x.support := by
  obtain ⟨_,h⟩ := x.exists_lies_letters
  exact x.support_spec ⟨_,has_of_mem h.mem⟩

lemma HasSupport.eq (h : x.HasSupport m) : x.support = m := x.support_spec'.unique h

lemma mem_letters_iff : x ∈ packet (l.map Letter.toIrr) ↔ x.support = ↑l := by
  rw [in_letters_iff]
  exact ⟨HasSupport.eq, fun h => h ▸ x.support_spec'⟩

lemma support_cut (hc : (y,z) ∈ x.cuts) : y.support + z.support = x.support := by
  obtain ⟨_,_,hy,hz,e⟩ := x.support_spec'.cut hc
  rw [hy.eq, hz.eq, e]

lemma support_cross (h : z ∈ x.cross y) : z.support = x.support + y.support :=
  (x.support_spec'.cross y.support_spec' h).eq

lemma support_packet {l : List (Irr K)} (hx : x ∈ packet l) :
    x.support = (l.map Irr.support).sum := by
  induction l generalizing x with
  | nil =>
    simp at hx
    subst x
    exact has_one.eq
  | cons a l ih =>
    obtain ⟨y,hy,h⟩ := mem_packet_cons.mp hx
    rw [support_cross h, List.map_cons, List.sum_cons, ih hy]

private lemma support_dual' (x : Irr K) : x.dual.support = x.support.map Letter.dual := by
  obtain ⟨l,hl,hx⟩ := x.support_spec'
  rw [← mem_packet] at hx
  rw [← hl, Multiset.map_coe, ← mem_letters_iff]
  clear hl
  induction l generalizing x with
  | nil =>
    simp at hx
    subst x
    simpa using (eq_one_of_rank_zero (x := (1 : Irr K).dual) rfl)
  | cons a l ih =>
    rw [List.map_cons, mem_packet_cons] at hx
    rw [List.map_cons, List.map_cons, mem_packet_cons, Letter.toIrr_dual]
    obtain ⟨y,hy,h⟩ := hx
    exact ⟨_,ih y hy,by rw [cross_dual]; exact Multiset.mem_map.mpr ⟨_,h,rfl⟩⟩

private lemma support_conjugate' (x : Irr K) :
    x.conjugate.support = x.support.map Letter.conjugate := by
  obtain ⟨l,hx⟩ := x.exists_lies_letters
  have he : (l.map Letter.conjugate).map Letter.toIrr =
      (l.map Letter.toIrr).map Irr.conjugate := by
    simp [List.map_map, Function.comp_def, Letter.toIrr_conjugate]
  rw [mem_letters_iff.mp hx.mem, Multiset.map_coe, ← mem_letters_iff, he]
  exact mem_packet.mpr hx.embeds.conjugate_induce.occurs

end Irr

theorem supportTheory_of_hopf [HopfTheory K] : SupportTheory K where
  constituents_induce_perm h := packet_perm h
  occurs_induce_letters_iff x l := mem_packet.symm.trans Irr.mem_letters_iff
  embeds_induce_support x := by
    obtain ⟨l,h⟩ := x.exists_lies_letters
    exact ⟨l,(Irr.mem_letters_iff.mp h.mem).symm,h.embeds⟩
  support_prodAt hx hp ht := by
    apply Irr.support_cross
    rw [Irr.mem_cross]
    exact (((HIso.prod (HIso.ofRep hp) (HIso.ofRep ht)).trans
      (prod_prodAt _ _ _)).occurs_iff _).mpr hx
  support_induce hx := Irr.support_packet (mem_packet.mpr hx)
  central_eq_support x := by
    obtain ⟨l,hl,hx⟩ := x.support_spec'
    rw [hx.central_eq (hasCentral_induce _), ← hl, List.map_map, Multiset.map_coe,
      Multiset.prod_coe]
    rfl
  support_dual x := x.support_dual'
  support_conjugate x := x.support_conjugate'
  support_hermDual x := by
    rw [Irr.hermDual, Irr.support_conjugate', Irr.support_dual', Multiset.map_map]
    congr 1
    funext a
    exact Letter.conjugate_dual a
  support_twist x χ := by
    obtain ⟨l,h⟩ := x.exists_lies_letters
    have he : (l.map (fun a => a.twist χ)).map Letter.toIrr =
        (l.map Letter.toIrr).map (fun y => y.twist χ) := by
      simp [List.map_map, Function.comp_def, Letter.toIrr_twist]
    rw [Irr.mem_letters_iff.mp h.mem, Multiset.map_coe, ← Irr.mem_letters_iff, he]
    exact mem_packet.mpr (h.embeds.twist_induce χ).occurs
  support_toIrr a := (Irr.has_letter a).eq

end OAI.NumberTheory.Langlands.BZ
