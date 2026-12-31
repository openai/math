module

public import OAI.Geometry.Langlands.EF.Tile.Setup.Passport

/-!
# Spoke lanes synchronize hub and column messages
-/


@[expose] public section

noncomputable section

namespace OAI.Geometry.Langlands.EF.Tile.Setup

open Currency.Param

variable (c : Setup)

abbrev Parcels (f : c.Fam) := c.Col f → c.Msg
abbrev Cargo := (z : c.Key) → c.Parcels z.1

def sent (f : c.Fam) (i : c.Col f) (d : c.Chunk) (j : c.PathJob f) : Bool :=
  decide (d.val < count j i)

def spoke (J : c.Jobs) (S : c.Stamps) (M N : c.Cargo)
    (f : c.Fam) (i : c.Col f) (d : c.Chunk) (r : c.Addr) : c.Letter :=
  let a := S f i r
  ((c.sent f i d (J (f,r)), M (f,r) i d),
   (c.sent f i d a.2.2, a.1, N (f,r) i d))

def distribute (σ : c.Perm) (τ : c.Tokens) (M : c.Cargo) : c.Cargo :=
  fun z i => M (z.1,(c.rowAt σ τ z.1 i).symm z.2) i

lemma distribute_rowAt (σ τ M f i a) :
    c.distribute σ τ M (f,c.rowAt σ τ f i a) i = M (f,a) i := by
  unfold distribute
  dsimp only
  rw [Equiv.symm_apply_apply]

lemma spoke_aligned (σ τ J M f i d) :
    c.Aligned (c.spoke J (c.prediction σ τ J) M (c.distribute σ τ M) f i d) :=
  ⟨(c.rowAt σ τ f i).symm, fun _ => rfl⟩


def Used (J : c.Jobs) (S : c.Stamps) (M N : c.Cargo) : Prop :=
  (∀ z i, Active (J z) i (M z i)) ∧
  (∀ f r i, Active (S f i r).2.2 i (N (f,r) i))

lemma cargo_eq {σ τ J M N} (h : c.Used J (c.prediction σ τ J) M N)
    (hs : ∀ f i d, c.Coherent (c.spoke J (c.prediction σ τ J) M N f i d)) :
    N = c.distribute σ τ M := by
  funext ⟨f,r⟩ i d
  let a := (c.rowAt σ τ f i).symm r
  change N (f,r) i d = M (f,a) i d
  by_cases h' : d.val < count (J (f,a)) i
  · exact (hs f i d).message r (decide_eq_true h')
  · exact (h.2 f r i d (le_of_not_gt h')).trans (h.1 (f,a) i d (le_of_not_gt h')).symm

abbrev Aux := c.Layers × c.Stamps × c.Cargo

def standard (σ : c.Perm) (τ : c.Tokens) (J : c.Jobs) (M : c.Cargo) : c.Aux :=
  (c.dst σ τ, c.prediction σ τ J, c.distribute σ τ M)

def letters (t : c.Addr → c.Addr) (τ : c.Tokens) (J : c.Jobs) (M : c.Cargo) (w : c.Aux) :
    c.Letters
  | none => c.metadata t τ w.1 w.2.1
  | some ⟨f,i,d⟩ => c.spoke J w.2.1 M w.2.2 f i d

def mail (t : c.Addr → c.Addr) (τ : c.Tokens) (J : c.Jobs) (M : c.Cargo) (w : c.Aux) :=
  c.post (c.letters t τ J M w)


lemma match_standard (σ : c.Perm) (τ J M) :
    Post.Matches (c.mail σ τ J M (c.standard σ τ J M)) := by
  apply c.post_match
  rintro (_|⟨f,i,d⟩)
  · exact c.metadata_aligned σ τ J
  · exact c.spoke_aligned σ τ J M f i d

lemma match_bij {t τ J M w} (h : Post.Matches (c.mail t τ J M w)) :
    Function.Bijective t :=
  c.metadata_bij (c.coherent _ h none)

lemma aux_eq {σ : c.Perm} {τ J M w} (h : Post.Matches (c.mail σ τ J M w))
    (ha : c.Audit τ J w.2.1) (hu : c.Used J w.2.1 M w.2.2) :
    w = c.standard σ τ J M := by
  rcases w with ⟨D,S,N⟩
  obtain ⟨hd,hs⟩ := c.stamps_eq (c.coherent _ h none) ha
  change D = _ at hd
  change S = _ at hs
  subst D S
  exact Prod.ext rfl (Prod.ext rfl (c.cargo_eq hu (fun f i d =>
    c.coherent _ h (some ⟨f,i,d⟩))))

lemma sum_sent (f i j) :
    (∑ᶠ d, (c.sent f i d j).toNat) = count j i := by
  have hj : count j i ≤ 2 ^ c.p.b := (BitVec.isLt _).le
  let e : {d // c.sent f i d j = true} ≃ Fin (count j i) :=
    ⟨fun d => ⟨d.val.val, of_decide_eq_true d.property⟩,
     fun d => ⟨⟨_, d.isLt.trans_le hj⟩, decide_eq_true d.isLt⟩, fun _ => rfl, fun _ => rfl⟩
  rw [← card_as_sum, Nat.card_congr e, Nat.card_fin]


private lemma sum_option {ι : Type} [Finite ι] (f : Option ι → ℕ) :
    (∑ᶠ l, f l) = f none + ∑ᶠ s, f (some s) := by
  let := Fintype.ofFinite ι
  rw [finsum_eq_sum_of_fintype, Fintype.sum_option, finsum_eq_sum_of_fintype]

lemma load_mail (t τ J M w) :
    Post.load (c.mail t τ J M w) = c.score J := by
  unfold mail
  rw [post_load]
  calc
    _ = ∑ᶠ a, (1 + ∑ᶠ f, c.work (J (f,a))) := by
      apply finsum_congr
      intro a
      rw [sum_option, FS.sum_sigma]
      refine congrArg₂ (·+·) rfl (finsum_congr ?_)
      intro f
      rw [FS.sum_prod_type]
      exact finsum_congr fun i => c.sum_sent f i _
    _ = _ := by
      rw [FS.sum_add, FS.sum_const, card_addr, smul_eq_mul, mul_one, FS.sum_comm]
      unfold score
      conv_rhs => rw [FS.sum_prod_type]

end OAI.Geometry.Langlands.EF.Tile.Setup
