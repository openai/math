module

public import OAI.Geometry.Langlands.EF.Tile.Setup

/-!
# Partitioning arcs by source into layers
-/

@[expose] public section

noncomputable section

namespace OAI.Geometry.Langlands.EF.Tile.Setup

open Currency.Param

variable (c : Setup)

def size (x : c.Mask) := Nat.card {a // x a = true}

lemma size_le (x : c.Mask) : c.size x ≤ c.m :=
  (Nat.card_le_card_of_injective _ Subtype.val_injective).trans_eq c.card_addr

lemma size_comp (x : c.Mask) (σ : c.Perm) : c.size (fun a => x (σ a)) = c.size x :=
  Nat.card_congr (σ.subtypeEquiv (fun _ => Iff.rfl))

def index : c.Addr ≃ Fin c.m := ⟨BitVec.toFin, BitVec.ofFin, fun _ => rfl, fun _ => rfl⟩

/-- Position → address. -/
def place (x : c.Mask) : c.Perm :=
  c.index.trans ((c.compactor.perm (fun i => x (c.index.symm i))).trans c.index.symm)

/-- Address → linear position. -/
def rank (x : c.Mask) : c.Addr ≃ Fin c.m :=
  (c.place x).symm.trans c.index

lemma placed (x : c.Mask) (r) :
    x (c.place x r) = true ↔ (c.index r).val < c.size x :=
  (c.compactor.spec (fun i => x (c.index.symm i)) (c.index r)).trans (by
    have h : Nat.card {i // x (c.index.symm i) = true} = c.size x :=
      Nat.card_congr (c.index.symm.subtypeEquiv (fun _ => Iff.rfl))
    rw [h])

lemma ranked (x : c.Mask) (a) :
    (c.rank x a).val < c.size x ↔ x a = true :=
  (c.placed x ((c.place x).symm a)).symm.trans (by rw [Equiv.apply_symm_apply])

lemma Hpos : 0 < c.p.H := lt_trans Nat.zero_lt_one c.p.H_gt

def full (x : c.Mask) (n : ℕ) : Bool :=
  decide (n / c.p.H < c.size x / c.p.H)

/-- Divide the compacted prefix into consecutive full blocks of H and
a short remainder. `stripe` selects rank i within each full block
(or selects the whole remainder in the singleton case). -/
def stripe (x : c.Mask) (regular : Bool) (i : ℕ) : c.Mask :=
  fun a => decide (x a = true ∧ c.full x (c.rank x a).val = regular ∧
    (regular = true → (c.rank x a).val % c.p.H = i))

lemma stripe_iff (x : c.Mask) (r i a) :
    c.stripe x r i a = true ↔ x a = true ∧ c.full x (c.rank x a).val = r ∧
      (r = true → (c.rank x a).val % c.p.H = i) :=
  decide_eq_true_iff

private lemma div_mod_inj {x y h : ℕ}
    (h₁ : x/h = y/h) (h₂ : x%h = y%h) : x = y :=
  (Nat.mod_add_div x h).symm.trans (by rw [h₁, h₂, Nat.mod_add_div])

lemma size_regular (x : c.Mask) {i} (hi : i < c.p.H) :
    c.size (c.stripe x true i) = c.size x / c.p.H := by
  let f : {a // c.stripe x true i a = true} → Fin (c.size x / c.p.H) :=
    fun a => ⟨(c.rank x a.1).val / c.p.H,
      of_decide_eq_true ((c.stripe_iff ..).mp a.2).2.1⟩
  refine (Nat.card_congr (Equiv.ofBijective f ⟨?_,?_⟩)).trans (Nat.card_fin _)

  · rintro ⟨a, ha⟩ ⟨b, hb⟩ e
    apply Subtype.ext
    exact (c.rank x).injective (Fin.ext (div_mod_inj (h := c.p.H) (congrArg Fin.val e)
      ((((c.stripe_iff ..).mp ha).2.2 rfl).trans (((c.stripe_iff ..).mp hb).2.2 rfl).symm)))
  · intro j
    let n := i + c.p.H * j.val
    have d : n / c.p.H = j.val := by
      rw [Nat.add_mul_div_left _ _ c.Hpos, Nat.div_eq_of_lt hi, zero_add]
    have m : n % c.p.H = i := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi]
    have h : n / c.p.H < c.size x / c.p.H := d.trans_lt j.isLt
    have hn : n < c.size x := lt_of_not_ge fun e => (Nat.div_le_div_right e).not_gt h
    obtain ⟨a, ha⟩ := (c.rank x).surjective ⟨n, hn.trans_le (c.size_le _)⟩
    refine ⟨⟨a, ?_⟩, Fin.ext ?_⟩
    · apply (c.stripe_iff ..).mpr
      rw [← c.ranked, ha]
      exact ⟨hn, decide_eq_true h, fun _ => m⟩
    · change (c.rank x a).val / _ = _
      rw [ha]; exact d

lemma size_remainder (x : c.Mask) (i) :
    c.size (c.stripe x false i) ≤ c.p.H := by
  let f : {a // c.stripe x false i a = true} → Fin c.p.H :=
    fun a => ⟨(c.rank x a.1).val % c.p.H, Nat.mod_lt _ c.Hpos⟩
  have eqd (a : {a // c.stripe x false i a = true}) :
      (c.rank x a.1).val / c.p.H = c.size x / c.p.H := by
    obtain ⟨ha, hb, _⟩ := (c.stripe_iff ..).mp a.2
    exact le_antisymm (Nat.div_le_div_right ((c.ranked ..).mpr ha).le)
      (le_of_not_gt (of_decide_eq_false hb))
  refine (Nat.card_le_card_of_injective f ?_).trans_eq (Nat.card_fin _)
  exact fun a b e => Subtype.ext ((c.rank x).injective (Fin.ext
    (div_mod_inj ((eqd a).trans (eqd b).symm) (congrArg Fin.val e))))

variable (τ : c.Tokens)

def bin (b : BitVec c.p.B) : c.Mask := fun a => decide ((τ a).2.2 = b)

def src : c.Layers := fun f i => c.stripe (c.bin τ f.1) f.2 i.val

lemma src_bin (f i a) (ha : c.src τ f i a = true) :
    (τ a).2.2 = f.1 :=
  of_decide_eq_true ((c.stripe_iff ..).mp ha).1

lemma src_exists (a) : ∃ f i, c.src τ f i a = true := by
  let b := (τ a).2.2
  let x := c.bin τ b
  have hx : x a = true := decide_eq_true rfl
  cases e : c.full x (c.rank x a).val

  · exact ⟨(b,false), 0, (c.stripe_iff ..).mpr ⟨hx, e, by simp⟩⟩
  · exact ⟨(b,true), ⟨_, Nat.mod_lt _ c.Hpos⟩, (c.stripe_iff ..).mpr ⟨hx, e, fun _ => rfl⟩⟩

lemma src_fam {f i g j a}
    (h : c.src τ f i a = true) (h' : c.src τ g j a = true) : f = g := by
  have h₁ := (c.src_bin τ _ _ _ h).symm.trans (c.src_bin τ _ _ _ h')
  apply Prod.ext h₁
  rw [← ((c.stripe_iff ..).mp h).2.1, ← ((c.stripe_iff ..).mp h').2.1, h₁]

lemma src_step {f i j a}
    (h : c.src τ f i a = true) (h' : c.src τ f j a = true) : i = j := by
  rcases f with ⟨_,_ | _⟩
  · exact @Subsingleton.elim (Fin 1) _ _ _
  · exact Fin.ext ((((c.stripe_iff ..).mp h).2.2 rfl).symm.trans
      (((c.stripe_iff ..).mp h').2.2 rfl))

lemma size_src (f : c.Fam) (i j) :
    c.size (c.src τ f i) = c.size (c.src τ f j) := by
  rcases f with ⟨_,_ | _⟩
  · rw [@Subsingleton.elim (Fin 1) _ i j]
  · exact (c.size_regular _ i.isLt).trans (c.size_regular _ j.isLt).symm

/-- Live positions (same in all columns). -/
def live (z : c.Key) : Bool :=
  c.src τ z.1 0 (c.place (c.src τ z.1 0) z.2)

lemma live_src (f i r) :
    c.src τ f i (c.place (c.src τ f i) r) = c.live τ (f,r) := by
  apply Bool.eq_iff_iff.mpr
  unfold live
  rw [placed, placed, c.size_src τ f i 0]

lemma sparse (f : c.Fam) (h : c.h f = 1) :
    c.size (fun r => c.live τ (f,r)) ≤ c.p.H := by
  refine (c.size_comp (c.src τ f 0) (c.place (c.src τ f 0))).trans_le ?_
  rcases f with ⟨_,_ | _⟩
  · exact c.size_remainder _ _
  · exact (c.p.H_gt.ne' h).elim

end OAI.Geometry.Langlands.EF.Tile.Setup
