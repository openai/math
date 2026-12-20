module
public import OAI.NumberTheory.EllipticRank.Gate.Ord.Ramp

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

open Gems OAI.NumberTheory.RankCircuits Flow

abbrev Shard.dbl (r : Shard) := Shard.prod {label := Bool} r
abbrev Shard.two (r : Shard) : Lift r r.dbl := Lift.repeatBy r _

namespace Stage
variable (t : Stage) {r : Shard} (a : Shape (t.g r))

abbrev enlist : (a.Label × a.Label) ≃+ (a.prod a).Label where
  toFun p i := (p.1 i,p.2 i)
  invFun x := (fun i => (x i).1,fun i => (x i).2)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- Present a pair as a single label on double the shards. -/
abbrev sheets : (a.Label × a.Label) ≃+ (t.adjust r.dbl a).Label where
  toFun p
    | ((false,k),i) => p.1 (k,i)
    | ((true,k),i) => p.2 (k,i)
  invFun x := (fun i => x ((false,i.1),i.2), fun i => x ((true,i.1),i.2))
  left_inv _ := rfl
  right_inv _ := by funext ⟨⟨b,_⟩,_⟩; cases b <;> rfl
  map_add' _ _ := by funext ⟨⟨b,_⟩,_⟩; cases b <;> rfl

abbrev stretch := (t.enlist a).symm.trans (t.sheets a)

lemma stretch_le :
    (t.ramp (t.adjust r.dbl a)).pull (t.stretch a) ≤ t.ramp (a.prod a) := by
  rw [ramp,Test.sum_pull,Test.sum_le]
  rintro ⟨⟨b,k⟩,i⟩ _
  rw [Test.exact_pull,ramp]
  apply le_trans _ (Test.le_sum (Finset.mem_univ (k,i)))
  cases b
  · exact Test.exact_le.mpr fun _ _ e => congrArg Prod.fst (e.eq le_rfl)
  · exact Test.exact_le.mpr fun _ _ e => congrArg Prod.snd (e.eq le_rfl)

lemma sheet_copy {F : Flow} (x : Deck F a.Label) :
    r.two.copy a x = (x.prod x).map (t.sheets a).toAddMonoidHom := by
  rw [Shard.Lift.copy_sum,Fintype.sum_bool,add_comm,
    Deck.prod_eq,Deck.add_map,Deck.map_map,Deck.map_map]
  congr 2 <;> apply AddMonoidHom.ext <;> intro z <;> funext ⟨⟨b,k⟩,i⟩ <;>
    rw [Shard.Lift.scatter_at] <;>
    cases b <;> split <;> (first | rfl | contradiction)

lemma E_dbl : t.E r.dbl = 2*t.E r := by
  rw [r.two.E,show r.two.size = 2 from by change (Fintype.card Bool : ℝ) = _; simp]

lemma Z_dbl : t.Z r.dbl = 2*t.Z r := by rw [Z,Z,E_dbl,mul_assoc]

end Stage

namespace Pile
variable {t : Theater} {r : Shard} {a : Shape (t.g r)} (x : Pile t r (a.prod a))

abbrev stretch : Pile t r.dbl (t.adjust _ a) where
  packet := x.packet.map (t.stretch a) (t.stretch a).injective
  tone := by
    rintro ⟨⟨(_|_),k⟩,i⟩ z
    · exact x.tone (k,i) (.inl z)
    · exact x.tone (k,i) (.inr z)

lemma stretch_pile : x.stretch.pile = x.pile.map (t.stretch a).toAddMonoidHom := rfl

lemma stretch_e : x.stretch.e = x.e / 2 := by
  rw [e,Theater.Pe,t.E_dbl,div_mul_eq_div_div_swap]
  rfl

lemma stretch_ht : x.stretch.ht = x.ht / 2 := by
  rw [ht,Theater.Ph,t.Z_dbl,div_mul_eq_div_div_swap]
  rfl

lemma stretch_ramp : x.stretch.ramp ≤ x.ramp / 2 := by
  rw [ramp,ramp,x.stretch_pile,Deck.rank_map,t.Z_dbl,
    ← div_mul_eq_div_div_swap]
  exact div_le_div_of_nonneg_right (Deck.rank_mono _ _ (t.stretch_le a))
    (mul_nonneg (by norm_num) (t.Z_pos r).le)
