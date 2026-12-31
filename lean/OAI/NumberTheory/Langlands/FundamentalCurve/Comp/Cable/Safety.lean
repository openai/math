module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Cable.Trio
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Shield

/-! Guarded music preserves marker shares. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Cable
open ArithmeticIntersections Arith
open scoped Ac
variable {B : Base} {L : ℝ} (t : Cable B L)

open FundamentalCurve.Toric Terrace Tile
variable [Venue B] {t} {ι : Type} [Fintype ι] {k : Keys t ι}
  {E U : B.R.Bundle}

namespace Trio
variable (r : Trio k E U)


variable {σ : Type}

abbrev Screen := Shield t.p σ r.frac (E.tensor U)

def Simple {A N} (i : Socket A N (E.tensor U)) :=
  N.Neutral ∧ ∃ f, k.Range A f r.b r.z ∧ ∀ j a, (r.u j).ge a = i.L ((f j).ge a)

structure Guarded (S : Screen (σ:=σ) r) : Prop where
  watch : r.Simple S.wash
  glow : r.Simple S.glow
  act i j a : (S.act i).hom.push ((r.u j).ge a) ≤ (r.u j).ge a

variable {r} {S : Screen (σ:=σ) r}

lemma Simple.song {A N} {i : Socket A N (E.tensor U)} (h : r.Simple i) :
    ∃ (a : Alive A) (F : (t.amp a).Tune), Broad i F r.main r.z := by
  obtain ⟨n,f,h,e⟩ := h
  exact ⟨_,_,h.widen r.range i n e⟩

namespace Guarded
variable (g : r.Guarded S)
include g

omit [Fintype ι] in
lemma safe (j a) : S.Safe ((r.u j).ge a) where
  wash := by obtain ⟨_,_,_,e⟩ := g.watch; exact ⟨_,e ..⟩
  glow := by obtain ⟨_,_,_,e⟩ := g.glow; exact ⟨_,e ..⟩
  acts i := g.act i j a

omit [Fintype ι] in
lemma acts (i) : Attune r.main r.main (S.act i).hom :=
  r.range.pass r.range _ (S.act i).integral fun _ _ => g.act ..

lemma play {w} (p : 0 ≤ w) :
    (S.pref (t.T w)).Safe (Cable.play r.main w) where
  wash := by obtain ⟨_,_,h⟩ := g.watch.song; exact ⟨_,h.screen p⟩
  glow := by obtain ⟨_,_,h⟩ := g.glow.song; exact ⟨_,h.screen p⟩
  acts i := (g.acts i).screen p

lemma tip {d w} (p : 0 ≤ d) (l : d ≤ w) :
    (S.pref (t.T d)).Safe (Cable.tip (Cable.play r.main) w d) where
  wash := by obtain ⟨_,_,h⟩ := g.watch.song; exact ⟨_,h.tip_eq p l⟩
  glow := by obtain ⟨_,_,h⟩ := g.glow.song; exact ⟨_,h.tip_eq p l⟩
  acts i := (g.acts i).tips p l

lemma field {w} (p : 0 ≤ w) (I a) :
    (S.pref (t.S I w)).Safe (r.main a I w) where
  wash := by obtain ⟨_,_,h⟩ := g.watch.song; exact ⟨_,h.wide a I p⟩
  glow := by obtain ⟨_,_,h⟩ := g.glow.song; exact ⟨_,h.wide a I p⟩
  acts i := (g.acts i).sends a I p

lemma slot (I a) :
    (S.pref (t.S I 0)).Safe (r.loud I a) where
  wash := by obtain ⟨_,_,h⟩ := g.watch.song; exact ⟨_,h.slot I a⟩
  glow := by obtain ⟨_,_,h⟩ := g.glow.song; exact ⟨_,h.slot I a⟩
  acts i := (g.acts i).slot I a

lemma tape {d} (p : 0 ≤ d) (a) :
    (S.pref (t.T d)).Safe (tapeNote r.main d a) where
  wash := by obtain ⟨_,_,h⟩ := g.watch.song; exact ⟨_,h.tape p a⟩
  glow := by obtain ⟨_,_,h⟩ := g.glow.song; exact ⟨_,h.tape p a⟩
  acts i := (g.acts i).tape p a

end Guarded
end Trio

lemma amp_early (e : Alive E) {u w} (hu : 0 ≤ u) (k : u ≤ w) :
    (t.amp e).early u w = t.early u w ⊗ₐ aid E.gen := by
  have hg := sub_nonneg.mpr k
  have h := add_sub_cancel u w
  apply (t.amp e).extend hu hg h
  · rw [(t.amp e).eh hu k,amp_head,tMap_seq_tMap,t.eh hu k,Mor.aid_seq,tMap_aid]; rfl
  · rw [(t.amp e).et hu hg h.le,amp_tail,tMap_seq_tMap,t.et hu hg h.le]
    rw [Mor.aid_seq]; exact ((tRight E.gen).map_zero _ _).symm

private lemma carries (A N : B.R.Bundle) (x : E.Cut) (f : Mor A.gen N.gen) :
    (f ⊗ₐ aid _).push (ambR A E x) ≤ ambR N E x := by
  rw [ambR_eq,ambR_eq,Sb.push_tensor,Mor.aid_push]
  exact Sb.tensor_mono le_top le_rfl

private lemma carries_eq (A N : B.R.Bundle) (x : E.Cut) {f : Mor A.gen N.gen} (h : f.IsIso) :
    (f ⊗ₐ aid _).push (ambR A E x) = ambR N E x := by
  rw [ambR_eq,ambR_eq,Sb.push_tensor,Mor.aid_push,Mor.push_top,h.epic.range]

namespace Trio.Guarded
variable {r : Trio k E U} {σ : Type} [Fintype σ] {S : r.Screen (σ:=σ)}

omit [Fintype ι] in
lemma stamp {A y} (h : (S.pref A).Safe y) (u : σ → σ) :
    SplitWith t.p r.frac (A.tensor (E.tensor U)) (ambR _ _ (S.marker u)) y := by
  rw [← S.pref_marker]
  exact h.split u

lemma rules (g : r.Guarded S) (u) :
    (t.external r.range.alive (S.marker u) r.frac).Rules r.main where
  early p q := by rw [amp_early _ p q]; exact carries ..
  late p q := by rw [amp_late _ _ p q]; exact carries ..
  head _ _ := by rw [amp_head]; exact carries ..
  steady := {
    lft_eq I _ _ p q := by rw [amp_lft]; exact carries_eq _ _ _ (t.la I p q)
    rgt_eq I _ _ p q := by rw [amp_rgt]; exact carries_eq _ _ _ (t.ra I p q)
  }
  marks I _ _ := by rw [amp_emitG]; exact carries ..
  play p := stamp (g.play p) u
  tip p q := stamp (g.tip p q) u
  level p a := stamp (g.tape p a) u
  field p I a := stamp (g.field p I a) u

variable {J : Shield t.p σ r.frac U}
lemma fits (g : r.Guarded (J.pref E))
    (m : r.mark = J.marker id) (alt : ∀ i, ∃ u, r.alt i = J.marker u)
    (price : ∀ i, (r.bonus i r.mark).d1 (r.bonus i (r.alt i)) ≤ (E.tensor U).rank * r.fee) :
    r.Fitting where
  accent := by rw [acc,m,← J.pref_marker]; exact g.rules id
  portion i := by
    obtain ⟨u,e⟩ := alt i
    have h := (J.safe_top.split u).size
    rw [top_inf_eq,Sb.rk_top] at h
    rw [e]; exact h
  share i a := by
    obtain ⟨u,e⟩ := alt i
    rw [e,← J.pref_marker]
    exact ((g.safe i a).split u).size
  keeps I i a p q h := by
    obtain ⟨u,e⟩ := alt i
    rw [e,← J.pref_marker]
    apply holds ((ambL _ _).monotone h)
    · exact (stamp (((g.slot I a).inf ((J.pref E).safeL _ q)).sup
        ((J.pref E).safeL _ p)) u).size
    · exact (stamp ((J.pref E).safeL _ p) u).size
  price := price

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Cable.Trio.Guarded
