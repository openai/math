module
public import OAI.NumberTheory.EllipticRank.Apex.Weave.Stencil

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

abbrev Tone := ℝ × ℝ × ℝ

namespace Tone

/-- Lex positive. -/
def Up (x : Tone) :=
  x.1 ≤ 0 → x.1 = 0 ∧ (x.2.1 ≤ 0 → x.2.1 = 0 ∧ 0 < x.2.2)

lemma boost {K : Set Tone} (cp : IsCompact K) (f g : Tone → ℝ)
    (cf : Continuous f) (cg : Continuous g)
    (h : ∀ x ∈ K, f x ≤ 0 → f x = 0 ∧ 1 < g x) :
    ∃ a : ℝ, ∀ x ∈ K, 1 < a*f x + g x := by
  have hp (x) (hx : x ∈ K) (hg : g x ≤ 1) : 0 < f x :=
    lt_of_not_ge fun he => hg.not_gt (h x hx he).2
  obtain ⟨b,hb⟩ := (cp.inter_right (isClosed_le cg continuous_const)).bddAbove_image
    (f := fun x => (1-g x)/f x)
    ((continuous_const.sub cg).continuousOn.div cf.continuousOn
      (fun x e => (hp x e.1 e.2).ne'))
  refine ⟨max (b+1) 0,fun x hx => ?_⟩
  rcases le_or_gt (g x) 1 with hg|hg
  · rw [← sub_lt_iff_lt_add, ← div_lt_iff₀ (hp _ hx hg)]
    exact lt_of_le_of_lt (hb ⟨x,⟨hx,hg⟩,rfl⟩)
      (lt_of_lt_of_le (lt_add_one _) (le_max_left ..))
  · have hf : 0 ≤ f x := le_of_not_gt fun hn => hn.ne (h _ hx hn.le).1
    exact hg.trans_le (le_add_of_nonneg_left (mul_nonneg (le_max_right ..) hf))

/-- Uniform scalarization on any compact lex-positive set. -/
lemma shift {K : Set Tone} (cp : IsCompact K) (h : ∀ x ∈ K, Up x) :
    ∃ f : Tone →L[ℝ] ℝ, ∀ x ∈ K, 1 ≤ f x := by
  have cp' := cp.inter_right (isClosed_le continuous_fst (continuous_const (y := 0)))
  have cp'' := cp'.inter_right
    (isClosed_le continuous_snd.fst (continuous_const (y := 0)))
  obtain ⟨c,hc⟩ := boost cp'' (fun x => x.2.2) (fun _ => 0)
    (by fun_prop) (by fun_prop) (fun x m u =>
      False.elim (u.not_gt (((h x m.1.1 m.1.2).2 m.2).2)))
  simp only [add_zero] at hc
  obtain ⟨b,hb⟩ := boost cp' (fun x => x.2.1) (fun x => c*x.2.2)
    (by fun_prop) (by fun_prop)
    (fun x m u => ⟨((h x m.1 m.2).2 u).1,hc x ⟨m,u⟩⟩)
  obtain ⟨a,ha⟩ := boost cp Prod.fst (fun x => b*x.2.1 + c*x.2.2)
    (by fun_prop) (by fun_prop) (fun x m u => ⟨(h x m u).1,hb x ⟨m,u⟩⟩)
  exact ⟨{ toFun := fun x => a*x.1 + (b*x.2.1 + c*x.2.2)
           map_add' := by intros; simp; ring
           map_smul' := by intros; simp; ring
           cont := by fun_prop },
    fun x hx => (ha x hx).le⟩

end Tone

namespace Stencil
open OAI.NumberTheory.RankCircuits Spectrum Set
variable {S : Scene} {C : Frame S} {F : Fleet} {G : Type}

/-- From continuous three-level scores with strict off-match gap on compact
closures to continuous scores with gap at least one on windows. -/
lemma tunes {J : Stencil C F G}
    (cp : ∀ s, IsCompact (closure (J.D s)))
    (a : F.Slot → C.M → Tone) (b : F.Entry → C.M → Tone)
    (ca : ∀ s, Continuous (a s)) (cb : ∀ j, Continuous (b j))
    (agree : ∀ j s t, Fleet.kept j s t → ∀ p r,
      p ∈ J.D s → r ∈ J.D t → a s p + a t r = b j (p+r))
    (gap : ∀ j s t, J.has j s t → ¬ Fleet.kept j s t →
      ∀ p ∈ closure (J.D s), ∀ r ∈ closure (J.D t), p+r ∈ closure (J.Z j) →
        Tone.Up (a s p + a t r - b j (p+r))) :
    Nonempty J.Scores := by
  let D j s t := (closure (J.D s) ×ˢ closure (J.D t)) ∩
    {x | x.1+x.2 ∈ closure (J.Z j)}
  let f j s t (x : C.M × C.M) := a s x.1 + a t x.2 - b j (x.1+x.2)
  let K := ⋃ j, ⋃ s, ⋃ t, ⋃ (_ : J.has j s t ∧ ¬ Fleet.kept j s t), f j s t '' D j s t
  have h : IsCompact K := isCompact_iUnion fun j => isCompact_iUnion fun s =>
    isCompact_iUnion fun t => isCompact_iUnion fun _ =>
      (((cp s).prod (cp t)).inter_right
        (isClosed_closure.preimage (continuous_fst.add continuous_snd))).image
          (by unfold f; fun_prop)
  obtain ⟨l,hl⟩ := Tone.shift h (by
    intro u hu
    simp only [K,mem_iUnion] at hu
    obtain ⟨j,s,t,⟨m,n⟩,x,hx,rfl⟩ := hu
    exact gap j s t m n _ hx.1.1 _ hx.1.2 hx.2)
  refine ⟨fun s p => l (a s p),fun j q => l (b j q),
    by fun_prop,by fun_prop,?_,?_⟩
  · intro j s t m p hp r hr
    rw [← map_add,agree _ _ _ m p r hp hr]
  · intro j s t m n p hp r hr hz
    rw [add_comm _ 1, ← le_sub_iff_add_le, ← map_add, ← map_sub]
    apply hl
    simp only [K,mem_iUnion]
    exact ⟨j,s,t,⟨m,n⟩,(p,r),⟨⟨subset_closure hp,subset_closure hr⟩,subset_closure hz⟩,rfl⟩

end Stencil
end OAI.NumberTheory.EllipticRank.Apex
