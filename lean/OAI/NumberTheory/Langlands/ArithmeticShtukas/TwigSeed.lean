module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sprig
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bloom
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Notes
import OAI.NumberTheory.Langlands.PP.CutsBasic

/-! Finite ladder sufficient to grow sprigs. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas
open scoped Ac
open FundamentalCurve
variable {B : Base} [B.R.NeutralTensor] {T : Tower B} [T.ProductLaws] (L : T.Lock)
variable {X Q Y : B.R.N}

def braidJoin (a b : L.unary.pred Y) :=
  L.axis false a ⊔ L.axis true b

structure Grain (f : Mor (X ⊗ₒ Q) Y) (a b : L.unary.pred Y) : Prop where
  joint (d : T.Z) : rk (a ⊔ L.shift d b) = rk (braidJoin L a b)
  pull (d : T.Z) : rk (L.unary.pre f (a ⊔ L.shift d b)) =
    rk ((L.prod Bool).pre f (braidJoin L a b))

def HasGrain : Prop :=
  ∀ {X}, 0 < (L.prod Bool).mass X → ∀ s : Set ((L.prod Bool).pred X),
    s.Finite → ∀ δ > (0 : ℝ),
    ∃ Q Y, 0 < (L.prod Bool).mass Q ∧ 0 < (L.prod Bool).mass Y ∧
    ∃ (f : Mor (X ⊗ₒ Q) Y) (a : (L.prod Bool).pred X → L.unary.pred Y) (b : L.unary.pred Y),
      Monotone a ∧ (∀ x, Grain L f (a x) b) ∧
      ∀ x ∈ s,
        rdist ((L.prod Bool).ten.cyl Q x) ((L.prod Bool).pre f (braidJoin L (a x) b)) ≤
          δ * (L.prod Bool).mass Q


lemma HasGrain.sprigs (h : HasGrain L) : HasSprigs L := by
  intro X hx x ε he
  obtain ⟨s,hs,H,hh,δ,hd,hδ⟩ := sprig_threshold _ hx x he
  obtain ⟨Q,Y,pq,py,f,a,b,ma,gg,ng⟩ := h hx _ hs δ hd
  have hl : -H < H := by linarith
  obtain ⟨A,_,An⟩ := trim_notes s hs _ _ hl.le a ma
  obtain ⟨D,_,Dn⟩ := trim_notes s hs _ _ hl.le (fun _ => b) monotone_const
  obtain ⟨g,gi,gn⟩ := trim_notes s hs _ _ hl.le
    (fun x => (L.prod Bool).pre f (braidJoin L (a x) b)) (fun _ _ h =>
      (L.prod Bool).pre_mono _ (sup_le_sup ((L.axis false).mono (ma h)) le_rfl))
  refine ⟨Q,Y,pq,py,f,-H,H,_,A,D,g,⟨⟨?_,rfl,?_,?_⟩,⟨?_,?_⟩,hl,b,Dn⟩⟩
  · rw [ge_jingle, An, ite_eq_left le_rfl]
    simp
  · intro u
    rw [gn, ge_jingle, An, Dn, Score.ge_constant]
    rcases le_or_gt (u:ℝ) (-H) with hu|hu
    · simp [hu, hu.trans hl.le]
    simp only [ite_eq_right hu.not_ge]
    split
    · rw [top_inf_eq]; rfl
    · rw [bot_inf_eq]
  · apply hδ Q g gi
    intro t ht ht'
    rw [gn, ite_eq_right ht.not_ge, ite_eq_left ht']
    exact ng _ (Set.mem_range_self _)

  · intro d u
    rw [ge_jingle, An, Dn]
    split
    · simp
    split
    · exact (gg (s.ge u)).joint d
    · simp
  · intro d u hu
    rw [gn, An, Dn]
    simp only [ite_eq_left hu]
    split
    · simp
    · exact (gg (s.ge u)).pull d

end OAI.NumberTheory.Langlands.ArithmeticShtukas
