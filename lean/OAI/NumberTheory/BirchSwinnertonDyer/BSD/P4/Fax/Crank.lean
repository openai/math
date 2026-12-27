module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax.Roll

/-!
# Height independence on the pin-owning axis
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax
open _root_.CategoryTheory CategoryTheory P2 SharedCat Msg Node Tile

variable {C : Context} {W : WX C} {m : Msg} {ℓ : Nat.Primes}
  {b : m.Bind ℓ} {R : Reel W b} {n : ℕ}

variable [Subsingleton W.α] {i j : W.I} {t t' : W.T}

structure Crank (m : Msg) (i : W.I) (t t' : W.T) : Prop where
  le : t ≤ t'
  iso (s) (w) : (m.boost (s := s) (i := i) le).Iso w
  sagIso (d J) (h : (m.sag i t d J).Up (m.sag i t' d J)) (w) : h.Iso w

namespace Crank
mk_iff_of_inductive_prop
  OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax.Reel.Rule
  OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax.Crank.rule_iff

variable (a : Crank m i t t')

include a

lemma src (s) : (m.groove i t s).Up (m.groove i t' s) := m.boost a.le

lemma tgt (d J) : (m.sag i t d J).Up (m.sag i t' d J) :=
  m.boost (add_le_add a.le le_rfl)

variable {L K J d : Cut ℝ} {cost cut : ℝ}
variable (p : Pace L K J cost) (z : ℤ)

abbrev Specs (x : (m.groove i t K).col R (m.word i 0)) (y : (m.sag i t d J).col R (m.word i cut)) :=
  ∀ (n) (B : b.Lane),
    B.Dom (recd (here n x)) → Reel.Rule p z B (recd (here n x)) (recd (here n y))

lemma specs (x : (m.groove i t K).col R (m.word i 0)) (y : (m.sag i t d J).col R (m.word i cut)) :
    Specs p z x y ↔ Specs p z ((a.src _).go x) ((a.tgt ..).go y) := by
  refine forall_congr' (fun n => forall_congr' (fun B => imp_congr ?_ ?_))
  · unfold Bind.Lane.Dom
    simp_rw [Up.here_go,Node.Up.recd_go _ m.hears m.hears]
    refine forall_congr' (fun r => imp_congr_right (fun _ => ?_))
    rw [← ((a.src K).inj (a.iso _ 1) R n).eq_iff,map_zero]
  · rw [rule_iff, rule_iff]
    unfold Bind.Lane.Dom
    simp_rw [Up.here_go,Node.Up.recd_go _ m.hears m.hears]
    have cancel u := (a.tgt d u).inj (a.sagIso _ _ _ 1) R n
    refine and_congr ?_ (and_congr ?_ ?_)
    · refine forall_congr' (fun r => imp_congr_right (fun _ => ?_))
      rw [← (cancel J).eq_iff,map_zero]
    · refine forall_congr' (fun r => imp_congr_right (fun _ => ?_))
      rw [← (cancel L).eq_iff,map_zsmul]
      simp only [Node.Up.chain]
    · refine forall_congr' (fun u => forall_congr' (fun v =>
        forall_congr' (fun hu => forall_congr' (fun hv =>
          imp_congr_right (fun _ => imp_congr ?_ ?_)))))
      · refine forall_congr' (fun r => imp_congr_right (fun _ => ?_))
        rw [← ((a.src v).inj (a.iso _ 1) R n).eq_iff,map_zero]
        simp only [Node.Up.chain]
      · refine forall_congr' (fun r => imp_congr_right (fun _ => ?_))
        rw [← (cancel u).eq_iff,map_zero]
        simp only [Node.Up.chain]


lemma roll : R.RollTo i t p cut ↔ R.RollTo i t' p cut := by
  constructor <;> rintro ⟨d,z,nz,r⟩ <;> refine ⟨d,z,nz,fun x w => ?_⟩
  · obtain ⟨x,w2,rfl⟩ := (a.src _).undo (a.iso _ _) w
    obtain ⟨y,wy,h⟩ := r x w2
    exact ⟨_,(a.tgt ..).write wy,(a.specs p z x y).mp h⟩
  · obtain ⟨y,wy,h⟩ := r _ ((a.src _).write w)
    obtain ⟨y,w2,rfl⟩ := (a.tgt ..).undo (a.sagIso ..) wy
    exact ⟨y,w2,(a.specs p z x y).mpr h⟩

omit a

private abbrev sun : Place ℚ := .infinite default

private lemma iso_bump {k : ℝ} (hk : 0 ≤ k) (e : t + bump i sun k = t') (s)
    (h : (m.groove i t s).Up (m.groove i t' s)) (w) : h.Iso w :=
  h.turn.fresh i (a := m.depthCut s) (b := WKey.duration sun ⟨k,hk⟩)
    (Pole.apart_def.mpr (by
      rintro (z|z)
      · by_cases hy : z.base = .finite m.p
        · right; simp [sun,WKey.duration,Pole.atBase_inl,hy]
        · left; simp [Msg.depthCut,WKey.duration,Pole.atBase_inl,hy]
      · left; simp [Msg.depthCut,WKey.duration])) (List.mem_singleton_self _) e _

private lemma crank {k : ℝ} (hk : 0 ≤ k) (e : t + bump i sun k = t') :
    Crank m i t t' where
  le := e ▸ le_add_of_nonneg_right (bump_pos _ _ hk)
  iso := fun s => iso_bump hk e s _
  sagIso _ _ h := iso_bump hk (by rw [add_right_comm,e]) _ h

private lemma roll_bump {k : ℝ} :
    R.RollTo i t p cut ↔ R.RollTo i (t + bump i sun k) p cut := by
  rcases le_total 0 k with hk|hk
  · exact (crank hk rfl).roll _
  · exact ((crank (neg_nonneg.mpr hk)
      (by rw [add_assoc, ← bump_add,add_neg_cancel,bump_zero,add_zero])).roll _).symm

/-- Width independence on the owner axis. -/
lemma adjust {u} (ne : i ≠ j) (h : Border t j u) (v : ℝ)
    (r : ∀ t', Border t' j u → Border t' i v → R.RollTo i t' p cut) :
    R.RollTo i t p cut := by
  let k := v - t.twist.width i R.k
  have g := h.bump ne sun k
  refine (roll_bump p).mpr (r _ g ⟨g.leg,g.seam,fun a => ?_⟩)
  rw [Subsingleton.elim a R.k]
  simp [bump,k]

end Crank
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax
