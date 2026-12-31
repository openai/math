module

public import OAI.NumberTheory.Langlands.Arena.Power

/-!
# Generation by forms
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Arena

variable {A : Arena} {I : Type}

/-- A family of degree-one elements generating a dense subalgebra. -/
structure Generates (f : I → A) : Prop where
  homog (i) : A.gr.Homog 1 (f i)
  ind (P : A → Prop) :
    IsClosed {x | P x} → P 1 → (∀ i, P (f i)) →
    (∀ (c : ℂ) x, P x → P (c • x)) →
    (∀ x y, P x → P y → P (x+y)) →
    (∀ x y, P x → P y → P (x*y)) → ∀ x, P x

def word (f : I → A) (l : List I) := (l.map f).prod

namespace Generates

variable {f : I → A} (g : Generates f)

include g

lemma word_homog (l) : A.gr.Homog l.length (word f l) := by
  induction l with
  | nil => exact A.homog_one
  | cons i l ih =>
    simpa [word,add_comm] using A.homog_mul (g.homog i) ih

/-- To induct on a closed linear property it suffices to test words. -/
@[elab_as_elim]
lemma word_induction {P : A → Prop} (x : A)
    (closed : IsClosed {x | P x}) (pw : ∀ l, P (word f l))
    (smul : ∀ (c : ℂ) x, P x → P (c • x))
    (add : ∀ x y, P x → P y → P (x+y)) : P x := by
  let Q (x : A) := ∀ l, P (x * word f l)
  let R (y : A) := ∀ x, Q x → Q (x*y)
  suffices h : ∀ y, R y by
    simpa [word] using h x 1 (fun l => by simpa using pw l) []
  apply g.ind
  · unfold R Q
    simp only [← Set.iInter_ofPred]
    exact isClosed_iInter fun x => isClosed_iInter fun _ => isClosed_iInter fun l =>
      closed.preimage (show Continuous (fun y => x*y*word f l) by fun_prop)
  · intro x hx; rwa [mul_one]
  · intro i x hx l; simpa [word,mul_assoc] using hx (i::l)
  · intro c y hy x hx l
    rw [mul_smul_comm, smul_mul_assoc]
    exact smul _ _ (hy x hx l)
  · intro y z hy hz x hx l
    rw [mul_add, add_mul]
    exact add _ _ (hy x hx l) (hz x hx l)
  · intro y z hy hz x hx
    rw [← mul_assoc]
    exact hz _ (hy _ hx)

lemma of_homog {d : ℤ} {x} (hx : A.gr.Homog d x) (P : A → Prop)
    (closed : IsClosed {x | P x}) (zero : P 0)
    (pw : ∀ l, d = l.length → P (word f l))
    (smul : ∀ (c : ℂ) x, P x → P (c • x))
    (add : ∀ x y, P x → P y → P (x+y)) : P x := by
  rw [← hx.proj_self]
  clear hx
  induction x using g.word_induction with
  | closed => exact closed.preimage (A.gr.proj d).continuous
  | pw l =>
    rw [(g.word_homog l).proj]
    split
    · exact pw l ‹_›
    · exact zero
  | smul c x hx => rw [map_smul]; exact smul _ _ hx
  | add x y hx hy => rw [map_add]; exact add _ _ hx hy

lemma of_pair {x} (hx : A.gr.Homog 2 x) (P : A → Prop)
    (closed : IsClosed {x | P x}) (zero : P 0)
    (pair : ∀ i j, P (f i * f j))
    (smul : ∀ (c : ℂ) x, P x → P (c • x))
    (add : ∀ x y, P x → P y → P (x+y)) : P x := by
  refine g.of_homog hx P closed zero ?_ smul add
  intro l h
  obtain ⟨i,j,rfl⟩ : ∃ i j, l = [i,j] := by
    match l with
    | [i,j] => exact ⟨i,j,rfl⟩
    | [] | [_] | _::_::_::_ => simp only [List.length] at h; omega
  simpa [word] using pair i j

lemma ext {B : Arena} {σ : ℂ →+* ℂ} {u v : SHom σ A B}
    (h : ∀ i, u (f i) = v (f i)) : u = v := by
  apply SHom.ext'
  refine g.ind (fun x => u x = v x) ?_ (by simp) h ?_ ?_ ?_
  · exact isClosed_eq (map_continuous _) (map_continuous _)
  · intro c x hx; rw [map_smulₛₗ,map_smulₛₗ,hx]
  · intro x y hx hy; rw [map_add,map_add,hx,hy]
  · intro x y hx hy; rw [map_mul,map_mul,hx,hy]

lemma eq_pair {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
    (u v : A →L[ℂ] B) (h : ∀ i j, u (f i * f j) = v (f i * f j))
    {x} (hx : A.gr.Homog 2 x) : u x = v x :=
  g.of_pair hx (fun x => u x = v x) (isClosed_eq u.continuous v.continuous) (by simp) h
    (fun _ _ hx => by rw [map_smul,map_smul,hx])
    (fun _ _ hx hy => by rw [map_add,map_add,hx,hy])

lemma powers (n : ℕ) :
    Generates (fun p : Fin n × I => A.leg p.1 (f p.2)) where
  homog p := (A.leg p.1).homog (g.homog p.2)
  ind P closed one h smul add mul := by
    refine A.leg_induction n P closed one (fun i => ?_) add smul mul
    refine g.ind (fun x => P (A.leg i x)) (closed.preimage (map_continuous _))
      (by rwa [map_one]) (fun j => h (i,j)) ?_ ?_ ?_
    · intro c x hx; rw [map_smul]; exact smul _ _ hx
    · intro x y hx hy; rw [map_add]; exact add _ _ hx hy
    · intro x y hx hy; rw [map_mul]; exact mul _ _ hx hy

end Generates
end OAI.NumberTheory.Langlands.Arena
