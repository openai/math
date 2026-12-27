module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.AirLeak
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Cloud.Leak
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Place.Jacobians

/-!
# One Cauchy step on active systems

The C12 transport inequality for a square gate factoring through mode
mixers and a meromorphic remittance. To pass to active systems, we
apply it coordinatewise to payloads with a spectator, extending the
remittance trivially.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Cal

open H.Row _root_.Filter Filter Topology World RS

variable {X : Type} [MetricSpace X] [Surface X] {I : Type}
variable {A B : Slot} {L M : ℕ → ℕ}
variable {p : Place}

structure Courier (p : Place) (H : Config X (I ⊕ I))
    (f : I ⊕ I → Reindex A A)
    (mid : Op (mode M * A) (mode L * A)) : Prop where
  tame : p.Tame mid
  remits : ∃ (d : X → ℕ) (δ : ℕ → I ⊕ I → ℂ),
    (Function.support d).Finite ∧ Tendsto δ p.u (𝓝 0) ∧
    ∀ᶠ i in p.u, Remits (L:=L i) (M:=M i) H d (δ i)
      (fun s => f s i) (mid i)

variable {H : Config X (I ⊕ I)} {f : I ⊕ I → Reindex A A}
    {pre : Op (mode L) (mode L)} {post : Op (mode L) (mode M)}
    {mid : Op (mode M * A) (mode L * A)}

/-! ### Padding -/

variable {C D E : Slot}

/-- Extend by an identity channel on the right and reassociate. -/
@[expose] def pad (B : Slot) (T : Op (C*A) (D*A)) : Op (C*(A*B)) (D*(A*B)) :=
  (Reindex.assoc C A B).mat ℂ ◆ (T ⍟ 1) ◆ (Reindex.assoc D A B).symm.mat ℂ

lemma pad_mm (B : Slot) (T : Op (C*A) (D*A)) (S : Op (D*A) (E*A)) :
    pad B (T ◆ S) = pad B T ◆ pad B S := by
  simp [pad]
  rw [← Mat.mm_assoc (T ⍟ _), Mat.kron_mm, Mat.mm_one]

lemma pad_first (A B : Slot) (T : Op C D) :
    pad (A:=A) B (T ⍟ 1) = T ⍟ 1 := by
  rw [pad, ← Mat.mm_assoc, Reindex.assoc_nat]
  simp

lemma pad_tame (B : Slot) {T : Op (C*A) (D*A)} (h : p.Tame T) :
    p.Tame (pad B T) :=
  .mm (Place.Cost.perm _).tame (.mm (h.kron .one) (Place.Cost.perm _).tame)

lemma pad_mulVec (B : Slot) (T : Op (C*A) (D*A)) (i : ℕ)
    (v : (D*(A*B)) i → ℂ) (c : C i) (a : A i) (b : B i) :
    (pad B T i).mulVec v (c,a,b) =
      (T i).mulVec (fun z => v (z.1,z.2,b)) (c,a) := by
  classical
  have h (d : D i) (u : A i) (s : B i) :
      pad B T i (c,a,b) (d,u,s) = if b = s then T i (c,a) (d,u) else 0 := by
    simp [pad]
    change T i (c,a) (d,u) * (1 : Matrix (B i) (B i) ℂ) b s = _
    simp [Matrix.one_apply]
  change ∑ x : D i × A i × B i, pad B T i (c,a,b) x * v x =
    ∑ x : D i × A i, T i (c,a) x * v (x.1,x.2,b)
  simp [Fintype.sum_prod_type,h]

lemma Courier.pad (h : Courier p H f mid) (B : Slot) :
    Courier p H (fun s => (f s).mul (.refl B)) (pad B mid) := by
  obtain ⟨d,δ,hd,hδ,e⟩ := h.remits
  refine ⟨pad_tame B h.tame, d, δ, hd, hδ, e.mono ?_⟩
  rintro i hi v ⟨a,b⟩
  convert hi (fun z => v (z.1,z.2,b)) a using 1
  · rfl
  · ext s j
    exact pad_mulVec B mid i v j ((f (.inr s) i).symm a) b

/-! ### Mixer cost and mode normalization -/

variable {e : Env} {c d : ℝ}
variable [Live A] [Live B] [Live C]

open Cloud H2

lemma mixer_zero {f : Op B A} (hp : e.Peers A B) (hc : 0 ≤ c) (h : e.Cost f c) :
    (0 : Cloud e A).leak f 0 ≤ c := by
  have ha : e.Admits f := Env.admits hp h.tame
  have h' : extend (e:=e) 0 f 0 ≤ shift c 0 :=
    (extend_le ha).mpr ⟨Carry.cost hp h, (shift_zero _).ge.trans (shift_mono hc le_rfl)⟩
  simpa [leak] using vol_mono h'

lemma mixer {f : Op B A} (hp : e.Peers A B) (hc : 0 ≤ c) (h : e.Cost f c)
    (x : Cloud e C) :
    ((0 : Cloud e A) ⊗ₛ x).leak (f ⍟ 1) ((0 : Cloud e B) ⊗ₛ x) ≤ c := by
  rw [leak_ten (Env.admits hp h.tame)]
  exact mixer_zero hp hc h

variable [Live (mode L)] [Live (mode M)]

lemma mode_peers (h : ∀ᶠ i in p.u, L i ≤ M i ∧ (M i : ℝ) ≤ c * L i) :
    p.Peers (mode L) (mode M) where
  fits := Place.fits_iff.mpr ⟨1,h.mono fun i hi => by
    simpa [Shape.dim] using hi.1⟩
  fits' := Place.fits_iff.mpr ⟨c,h.mono fun i hi => by
    simpa [Shape.dim] using hi.2⟩

lemma mode_tendsto (hp : p.Peers (mode M) (mode L))
    (hl : Tendsto (fun i => p.lam i * L i) p.u (𝓝 d)) :
    Tendsto (fun i => p.lam i * M i) p.u (𝓝 (d * p.ratio (mode M) (mode L))) := by
  refine (hl.mul hp.tendsto).congr fun i => ?_
  simp [Shape.dim]

  have h : 0 < (L i : ℝ) := by simpa [Shape.dim] using Shape.dim_pos (mode L) i
  field_simp

/-! ### Transport for a sandwich -/

lemma sandwich {pre : Op A A} {mid : Op (B*C) (A*C)} {post : Op A B}
    (hp : e.Peers B A) (hc : 0 ≤ c)
    (h₁ : e.Cost pre c) (hm : e.Tame mid) (h₂ : e.Cost post c)
    (x y : Cloud e C) :
    ((0 : Cloud e A) ⊗ₛ x).leak ((post ⍟ 1) ◆ mid ◆ (pre ⍟ 1))
        ((0 : Cloud e A) ⊗ₛ y) ≤
      2 * c + e.ratio B A * ((0 : Cloud e A) ⊗ₛ x).leak mid ((0 : Cloud e B) ⊗ₛ y) := by
  have a := (Env.admits (e:=e) .refl h₁.tame).kron (Env.Admits.one (A:=C))
  have b := Env.admits (hp.symm.mul .refl) hm
  have f := (Env.admits hp h₂.tame).kron (Env.Admits.one (A:=C))
  rw [←Mat.mm_assoc]
  refine (leak_mm a (f.mm b) _ ((0 : Cloud e A) ⊗ₛ x) _).trans ?_
  rw [Place.ratio_self,one_mul]
  refine (add_le_add (mixer .refl hc h₁ x) (leak_mm b f _ ((0 : Cloud e B) ⊗ₛ y) _)).trans ?_
  rw [hp.ratio_mul_right]
  linarith only [mixer hp hc h₂ y]

variable [GoodMetric X] [CompactSpace X] [ConnectedSpace X] [Finite I] [Nonempty I]

universe u

/-- Same-sheet location pair. -/
@[expose] def sides (I : Type) {Y : Type u} (x y : Y) : I ⊕ I → Y :=
  Sum.elim (fun _ => x) (fun _ => y)

lemma Courier.core (h : Courier e.toPlace H f mid)
    (hp : e.Peers (mode M) (mode L)) (hd : 0 < d)
    (hl : Tendsto (fun i => e.lam i * L i) e.u (𝓝 d))
    (hc : 0 ≤ c) (h₁ : e.Cost pre c) (h₂ : e.Cost post c)
    (x y : Core e A) :
    ((0 : Cloud e (mode L)) ⊗ₛ x.val).leak ((post ⍟ 1) ◆ mid ◆ (pre ⍟ 1))
        ((0 : Cloud e (mode L)) ⊗ₛ y.val) ≤ 2*c +
      Core.fee H (fun i => f i ◂ₛ sides I x y i) / (Nat.card I * d) := by
  refine (sandwich hp hc h₁ h.tame h₂ ..).trans (add_le_add le_rfl ?_)
  have hI : 0 < (Nat.card I : ℝ) := Nat.cast_pos.mpr Nat.card_pos
  refine (le_div_iff₀' (mul_pos hI hd)).mpr ?_
  rw [←mul_assoc, mul_assoc (Nat.card I : ℝ)]
  obtain ⟨k,δ,hk,hδ,r⟩ := h.remits
  have hm := mul_pos hd hp.pos
  refine le_trans ?_ (Core.transport H mid f k δ x y hk hδ r h.tame hd hl hm
    (mode_tendsto hp hl))
  refine mul_le_mul_of_nonneg_right ?_
    (leak_nonneg (Env.admits (hp.symm.mul .refl) h.tame) ..)
  exact mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_left hI.le (by linarith only [Real.two_le_pi])) hm.le

/-! ### Passage through spectators -/

lemma leak_pad {T : Op (C*A) (C*A)} (h : e.Tame T)
    (x y : Cloud e (C*(A*B))) :
    ((Reindex.assoc C A B).symm ◂ₛ x).leak (T ⍟ 1)
      ((Reindex.assoc C A B).symm ◂ₛ y) = x.leak (pad B T) y := by
  refine (Matches.perm ..).leak (Matches.perm ..) (Env.admits .refl (pad_tame B h)) ?_
  simp [pad]

variable {S : World}

lemma leak_payload {T : Op (C*A) (C*A)} (h : S.e.Tame T)
    {x y : S.Air A} {w : S.Layout} {a b : w.Shot A}
    (ha : x.val.Rep w a) (hb : y.val.Rep w b) :
    Tendsto (fun n => S.μ * ((0 : Cloud S.e C) ⊗ₛ (a n).val).leak (pad (w.slot n) T)
                           ((0 : Cloud S.e C) ⊗ₛ (b n).val)) deep
      (𝓝 (((0 : S.Air C) ⊗ₛ x).leak T ((0 : S.Air C) ⊗ₛ y))) := by
  refine (Air.leak_lim (Env.admits .refl h)
    (ha.bare_ten (fun _ => 0)) (hb.bare_ten (fun _ => 0))).congr fun n => ?_
  simp only [Core.val_perm,Core.val_ten,Core.val_zero,leak_pad h]

lemma j_payload {x y : S.Air A} {w : S.Layout} {a b : w.Shot A}
    (ha : x.val.Rep w a) (hb : y.val.Rep w b) :
    Tendsto (fun n => S.μ ^ 2 * Core.fee H (fun i =>
        (f i).mul (.refl _) ◂ₛ sides I (a n) (b n) i))
      deep (𝓝 (W.j H (fun i => f i ◂ₛ sides I x y i))) := by
  apply Air.j_lim H _ (w:=w) (a:=fun i n =>
    (f i).mul (.refl _) ◂ₛ sides I (a n) (b n) i)
  rintro (_|_)
  · exact ha.perm _
  · exact hb.perm _

/-- Cauchy bound in D units. -/
theorem Courier.air (h : Courier S.e.toPlace H f mid)
    (hp : S.e.Peers (mode M) (mode L)) (hd : 0 < d)
    (hl : Tendsto (fun i => S.e.lam i * L i) S.e.u (𝓝 d))
    (hc : 0 ≤ c) (h₁ : S.e.Cost pre c) (h₂ : S.e.Cost post c)
    (x y : S.Air A) :
    ((0 : S.Air (mode L)) ⊗ₛ x).leak ((post ⍟ 1) ◆ mid ◆ (pre ⍟ 1))
        ((0 : S.Air (mode L)) ⊗ₛ y) ≤ S.μ * (2*c) +
      W.j H (fun i => f i ◂ₛ sides I x y i) / (Nat.card I * d * S.μ) := by
  obtain ⟨w,a,b,ha,hb⟩ := x.val.common₂ y.val
  have t : S.e.Tame ((post ⍟ 1) ◆ mid ◆ (pre ⍟ 1)) :=
    (h₂.tame.kron .one).mm (h.tame.mm (h₁.tame.kron .one))
  refine le_of_tendsto_of_tendsto' (leak_payload t ha hb)
    (((j_payload ha hb).div_const _).const_add _) fun n => ?_
  rw [pad_mm,pad_mm,pad_first,pad_first]
  refine (mul_le_mul_of_nonneg_left
    ((h.pad _).core hp hd hl hc h₁ h₂ (a n) (b n)) S.μ_pos.le).trans_eq ?_
  have hn : 0 < (Nat.card I : ℝ) := Nat.cast_pos.mpr Nat.card_pos
  field_simp [S.μ_pos.ne']

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Cal
