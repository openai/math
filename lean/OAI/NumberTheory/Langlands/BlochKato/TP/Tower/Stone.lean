module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Tower.Flat
public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Compact

/-!
Inverse limits of Stone towers. And a uniform denominator lemma.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open Function

namespace Tower
variable {E : Point} {S T U : Tower E.R} {p : ℕ}

def Stone (T : Tower E.R) : Prop := ∀ n, E.Stone (T.X n)

namespace Stone

lemma prod (hs : S.Stone) (ht : T.Stone) : (S.prod T).Stone :=
  fun n => (hs n).prod (ht n)

lemma pi {ι : Type} [Countable ι] {D : ι → Tower E.R} (h : ∀ i, (D i).Stone) :
    (pi D).Stone :=
  fun n => .pi (fun i => h i n)

lemma ker (hs : S.Stone) (ht : T.Stone) (f : S ⟶t T) :
    f.ker.obj.Stone :=
  fun n => (hs n).submodule ((hs n).ker (ht n) (f.f n))

variable (h : T.Stone)
include h

lemma lim : E.Stone T.lim := by
  let f := LinearMap.pi (fun m =>
    (T.down (Nat.le_succ m)).comp (LinearMap.proj (φ := fun n => (T.X n).carrier) (m+1)))
  have hh := Point.Stone.pi h
  apply hh.submodule (A := T.threads)
  have e : (T.threads : Set (∀ n, T.X n)) = {x | f x = x} := by
    ext x
    exact ⟨fun hx => funext fun m => hx _, fun hx _ _ le =>
      T.compat_of_succ x (fun m => congrFun hx m) le⟩
  rw [e]
  exact hh.equalizer hh (E.equivar_linearMap _) (fun _ _ => rfl)

/-- Compact solution criterion, with parameters in a Stone set. -/
lemma solve {Z : Type} [MulAction E.M Z] (hz : E.Stone Z)
    (A : ∀ n, Set (Z × T.X n)) (hc : ∀ n, E.Compact (A n))
    (hd : ∀ {m n} (le : m ≤ n) z x, (z,x) ∈ A n → (z,T.down le x) ∈ A m)
    (z : Z) (he : ∀ n, ∃ x, (z,x) ∈ A n) :
    ∃ x : T.lim, ∀ n, (z,T.π n x) ∈ A n := by
  classical
  let X := Z × (∀ n, T.X n)
  have hx : E.Stone X := hz.prod (.pi h)
  let B (n : ℕ) : Set X :=
    (fun t => (t.1, t.2 n)) ⁻¹' A n ∩
      ⋂ (m : ℕ) (le : m ≤ n), {t | T.down le (t.2 n) = t.2 m}
  have mem (n) (t : X) : t ∈ B n ↔
      (t.1, t.2 n) ∈ A n ∧ ∀ ⦃m⦄ (le : m ≤ n), T.down le (t.2 n) = t.2 m := by simp [B]
  have cb (n) : E.Compact (B n) := by
    refine hx.inter (hx.preimage (hz.prod (h n)) (fun _ _ => rfl) (hc n)) ?_
    refine hx.iInter (fun m => hx.iInter (fun le => ?_))
    exact hx.equalizer (h m) (fun _ _ => E.equivar_linearMap (T.down le) _ _) (fun _ _ => rfl)
  have mb : Antitone B := by
    intro m n le t ht
    obtain ⟨ht, ct⟩ := (mem _ _).mp ht
    exact (mem _ _).mpr
      ⟨by rw [← ct le]; exact hd le _ _ ht,
       fun _ le' => by rw [← ct le, down_down, ct]⟩
  have : z ∈ Prod.fst '' (⋂ n, B n) := by
    rw [hx.image_iInter hz (fun _ _ => rfl) mb.directed_ge cb]
    refine Set.mem_iInter.mpr fun n => ?_
    obtain ⟨x, hx⟩ := he n
    let y (m : ℕ) : T.X m := if le : m ≤ n then T.down le x else 0
    refine ⟨(z,y), (mem _ _).mpr ⟨?_, ?_⟩, rfl⟩
    · simpa [y]
    · intro m le
      simp [y,le]
  obtain ⟨⟨z,y⟩, hy, rfl⟩ := this
  have g n := (mem _ _).mp (Set.mem_iInter.mp hy n)
  exact ⟨T.thread y (fun _ _ le => (g _).2 le), fun n => (g n).1⟩

lemma mem_range_π (n : ℕ) (x : T.X n) :
    x ∈ LinearMap.range (T.π n) ↔
      ∀ m (le : n ≤ m), x ∈ LinearMap.range (T.down le) := by
  constructor
  · rintro ⟨a, rfl⟩ m le
    exact ⟨_, T.down_π le a⟩
  intro hh
  let A m := ⋂ (le : n ≤ m), {t : T.X n × T.X m | T.down le t.2 = t.1}
  suffices ∃ a : T.lim, ∀ m, (x,T.π m a) ∈ A m by
    obtain ⟨a,ha⟩ := this
    specialize ha n
    simp [A] at ha
    exact ⟨a,ha⟩
  refine h.solve (h n) A ?_ ?_ x ?_
  · intro m
    have hm := (h n).prod (h m)
    exact hm.iInter (fun le => hm.equalizer (h n)
      (fun _ _ => E.equivar_linearMap (T.down le) _ _) (fun _ _ => rfl))
  · simp only [A, Set.mem_iInter, Set.mem_ofPred_eq]
    intro _ _ le z y h le'
    rw [down_down]
    apply h
  · intro m
    simp only [A, Set.mem_iInter, Set.mem_ofPred_eq]
    by_cases le : n ≤ m
    · obtain ⟨y, hy⟩ := hh m le
      exact ⟨y, fun _ => hy⟩
    · exact ⟨0, fun he => (le he).elim⟩

end Stone

namespace Hom

variable (f : S ⟶t T) (hs : S.Stone) (ht : T.Stone)
include hs ht

lemma mem_range_of_stone (x : T.lim) :
    x ∈ LinearMap.range f.lim ↔ ∀ n, T.π n x ∈ LinearMap.range (f.f n) := by
  constructor
  · rintro ⟨y, rfl⟩ n
    exact ⟨_, rfl⟩
  · intro h
    suffices ∃ y : S.lim, ∀ n, f.f n (S.π n y) = T.π n x by
      obtain ⟨y,hy⟩ := this
      exact ⟨y,T.ext hy⟩
    refine hs.solve ht.lim
      (fun n => {t | f.f n t.2 = T.π n t.1}) ?_ ?_ x h
    · intro n
      exact (ht.lim.prod (hs n)).equalizer (ht n)
        (fun _ _ => E.equivar_linearMap (f.f n) _ _)
        (fun _ _ => E.equivar_linearMap (T.π n) _ _)
    · simp only [Set.mem_ofPred_eq]
      intro m n le a b h
      rw [← down_f,h,down_π]

lemma lim_surj_of_stone (h : ∀ n, Surjective (f.f n)) : Surjective f.lim :=
  fun x => (f.mem_range_of_stone hs ht x).mpr (fun n => h n _)

lemma lim_exact_of_stone (g : T ⟶t U) (h : ∀ n, Exact (f.f n) (g.f n)) :
    Exact f.lim g.lim := by
  intro x
  constructor
  · intro hx
    refine (f.mem_range_of_stone hs ht x).mpr (fun n => (h n _).mp ?_)
    rw [← π_lim, hx, map_zero]
  · rintro ⟨y, rfl⟩
    refine U.ext fun n => ?_
    rw [π_lim, π_lim, (h n).apply_apply_eq_zero, map_zero]

end Hom

/-- Actual rational range inclusion uniformly over all levels and elements. -/
lemma range_bound_of_L (f : S ⟶t U) (g : T ⟶t U) (hs : S.Stone) (he : S.Epi)
    (h : LinearMap.range (f.L p) ≤ LinearMap.range (g.L p)) :
    ∃ k : ℕ, ∀ n x, p ^ k • f.f n x ∈ LinearMap.range (g.f n) := by
  obtain ⟨a, ha⟩ := hs.lim.compact.resolve_left Set.univ_nonempty.ne_empty
  obtain ⟨b, hb⟩ : f.L p (S.lim.inc p a) ∈ LinearMap.range (g.L p) := h ⟨_,rfl⟩
  obtain ⟨m, b, rfl⟩ := T.lim.exists_frac b
  rw [Hom.L_frac, Hom.L_inc] at hb
  have e : U.lim.inc p (g.lim b) = U.lim.inc p (p ^ m • f.lim a) := by
    rw [map_nsmul, ← hb, Ob.smul_frac]
  obtain ⟨k, ek⟩ := (U.lim.inc_eq_iff ..).mp e
  refine ⟨k+m, fun n x => ?_⟩
  obtain ⟨a', rfl⟩ := he.π_surjective n x
  obtain ⟨c, rfl⟩ : a' ∈ MulAction.orbit E.M a := by rw [ha]; trivial
  refine ⟨T.π n (c • p ^ k • b), ?_⟩
  rw [← Hom.π_lim, ← Hom.π_lim, E.equivar_linearMap g.lim, map_nsmul, ek,
      ← map_nsmul (U.π n), E.equivar_linearMap f.lim, ← mul_smul, pow_add, smul_comm c]

end Tower
end OAI.NumberTheory.Langlands.BlochKato.TP
