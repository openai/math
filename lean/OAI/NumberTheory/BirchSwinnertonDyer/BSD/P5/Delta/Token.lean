module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Billing
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Venue.Clipping

/-!
# Affordable arithmetic tokens

Integral earnings with the logarithmic digit estimate.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta

open _root_.CategoryTheory CategoryTheory P4

namespace Setting

variable (s : Setting)

/-- Sequence of earnings with a tame rate at digit parameter. -/
def Token (I : Finset ℝ) {X Y : s.Raw} (f : ℕ → (s.vault X ⟶ s.vault Y)) : Prop :=
  ∃ g : ℕ → (X ⟶ Y), s.W.tameA.GoodMap digitParam g ∧
    (∀ n, s.Over I (g n)) ∧ (∀ n, s.peek (g n) = f n)

variable {s} {I J : Finset ℝ} {X Y Z : s.Raw}

lemma Over.token {a : X ⟶ Y} (h : s.Over I a) : s.Token I (fun _ => s.peek a) :=
  ⟨_,TameSys.AllMap.const_map _ a,fun _ => h,fun _ => rfl⟩

lemma Earns.token {a : s.vault X ⟶ s.vault Y} (h : s.Earns I a) :
    s.Token I (fun _ => a) := by
  obtain ⟨_,h,rfl⟩ := h
  exact h.token

namespace Token
variable {f g : ℕ → (s.vault X ⟶ s.vault Y)}

lemma congr (u : s.Token I f) (e : ∀ n, f n = g n) : s.Token I g :=
  (funext e : f = g) ▸ u

lemma zero : s.Token I (fun _ => (0 : s.vault X ⟶ s.vault Y)) := Earns.zero.token

lemma earns (u : s.Token I f) (n) : s.Earns I (f n) :=
  let ⟨_,_,o,e⟩ := u
  ⟨_,o n,e n⟩

lemma mono (u : s.Token I f) (e : I ⊆ J) : s.Token J f :=
  let ⟨_,p,o,h⟩ := u
  ⟨_,p,fun n => (o n).mono e,h⟩

lemma add (u : s.Token I f) (v : s.Token I g) :
    s.Token I (fun n => f n + g n) :=
  let ⟨_,p,o,h⟩ := u
  let ⟨_,q,d,k⟩ := v
  ⟨_,p.add q,fun n => (o n).add (d n), fun n => by rw [peek_add,h,k]⟩

lemma sub (u : s.Token I f) (v : s.Token I g) :
    s.Token I (fun n => f n - g n) :=
  let ⟨_,p,o,h⟩ := u
  let ⟨_,q,d,k⟩ := v
  ⟨_,p.sub q,fun n => (o n).sub (d n), fun n => by rw [peek_sub,h,k]⟩

lemma comp {g : ℕ → (s.vault Y ⟶ s.vault Z)}
    (u : s.Token I f) (v : s.Token I g) :
    s.Token I (fun n => f n ≫ g n) :=
  let ⟨_,p,o,h⟩ := u
  let ⟨_,q,d,k⟩ := v
  ⟨_,p.comp q,fun n => (o n).comp (d n), fun n => by rw [peek_comp,h,k]⟩

lemma sum {T : Type*} {t : Finset T} {a : T → ℕ → (s.vault X ⟶ s.vault Y)}
    (h : ∀ i ∈ t, s.Token I (a i)) : s.Token I (fun n => ∑ i ∈ t, a i n) := by
  simp only [← Finset.sum_apply]
  exact Finset.sum_induction _ _ (fun _ _ => Token.add) Token.zero h

lemma binary {a : s.vault X ⟶ s.vault Y} (u : s.Earns I a)
    (d : ∀ n, f n = a ∨ f n = 0) : s.Token I f := by
  classical
  obtain ⟨g,o,h⟩ := u
  refine ⟨fun n => if f n = a then g else 0, ?_, ?_, ?_⟩
  · exact TameSys.GoodMap.glue (fun n => f n = a)
      ((TameSys.AllMap.const_map _ g).congr (fun n => (ite_eq_left n.2).symm))
      ((TameSys.AllMap.const_map _ 0).congr (fun n => (ite_eq_right n.2).symm))
  · intro n; beta_reduce; split; exact o; exact .zero
  · intro n
    beta_reduce; split
    next e => exact h.trans e.symm
    next e => rw [peek_zero,(d n).resolve_left e]

end Token

lemma HasLift.ofToken {g : Z ⟶ X} {f : ℕ → (s.vault X ⟶ s.vault Y)}
    (l : s.HasLift I g) (u : s.Token I (fun n => s.peek g ≫ f n)) :
    s.Token I f :=
  let ⟨_,o,h⟩ := l
  (o.token.comp u).congr (fun n => by rw [← Category.assoc,← peek_comp,h,peek_id,Category.id_comp])

end Setting

variable {s : Setting} {S : Venue s.k}
variable {Y : Ground s} {Z : Scene s} {q : Motif}

namespace Ply

variable {r : Motif} {B : Rim Y q r} (t : Ply B)

lemma map_token {f : ℕ → (t.A.raw ⟶ t.A.raw)}
    (u : s.Token t.X.face (fun n => s.peek (f n))) :
    s.Token t.Z.face (fun n => s.peek (t.map t (f n))) := by
  have hf (n) : s.Over t.X.face (f n) := (u.earns n).verified rfl
  simp only [fun n => t.map_slices t (hf n),Setting.peek_sum,Setting.peek_comp]
  exact Setting.Token.sum (fun j _ =>
    (t.blot_over j).token.comp ((u.mono t.joint.left).comp (t.ink_over j).token))

end Ply

namespace Venue

variable (p : Stamp) (h : S.Calm)

/-- Affordable spoke digits. -/
lemma asks_token {i} (hi : S.Leaf i) (c d)
    (fit : ∀ t, 0 < S.wind i () t → t ∈ d.frame) :
    s.Token S.face (fun n => s.peek ((S.sharp p h).cut (S.asks i c d n))) :=
  ⟨_,asks_price p h hi c d fit,fun _ => sharp_over p h _,fun _ => rfl⟩

/-- With spectators. -/
lemma sector_token (B : Rim Y (p.mark S.root) q)
    (e : S.scene.Joint Y Z) (C : Blank Z q)
    {σ : ℕ → Set (ℝ → ℝ)} (a : ∀ n, IsSector S.face (σ n))
    (u : s.Token S.face (fun n => s.peek ((S.sharp p h).cut (σ n)))) :
    s.Token Z.face (fun n => C.mask.cut (S.listen ⁻¹' σ n)) :=
  ((ply p B C e).map_token u).congr (fun n => peek_exterior_sharp p B e C h (a n))

end Venue

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta
