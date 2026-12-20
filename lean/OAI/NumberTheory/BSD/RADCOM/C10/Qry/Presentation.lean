module

public import OAI.NumberTheory.BSD.RADCOM.C10.Qry.RawPress
public import OAI.NumberTheory.BSD.RADCOM.C10.PinSum.Weighs
import OAI.NumberTheory.BSD.RADCOM.HMat.Tactic

/-!
# Descending to pressure by link

The choice in the pressure definition: any fresh presentation.
We prove uniqueness by comparing to the singleton presentation.
Combine the queries on fresh disjoint supports; consider two
block-split covariances, so for each presentation the other's
extra anchors are neutral spectators. Apply the raw-pressure
cross-term comparison to move between the two splittings.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C10
open Sheet

variable {I J K : Type} {P : Pins I} {Q : Pins J}

namespace PinEmb

variable [Finite I]

def noPin (Q : Pins J) (f : I ↪ J) : PinEmb (.empty I) Q :=
  ⟨f, show Empty ↪ Q.J from Function.Embedding.ofIsEmpty,
    QMat.ext fun _ j => Empty.elim j⟩

theorem sum_noPin [Finite K] {e : PinEmb P Q} {f : K ↪ J}
    (hs : Split e.anc f) (hp : Function.Surjective e.pin) :
    PinSum e (noPin Q f) :=
  ⟨hs, fun _ j => Empty.elim j, fun j => .inl (hp j)⟩

variable [Finite J]

theorem sum_inl (P : Pins I) (J : Type) [Finite J] :
    PinSum (P.mapEmb (.inl : I ↪ I ⊕ J)) (noPin _ .inr) :=
  sum_noPin (Split.inl_inr ..) Function.surjective_id

/-- Factor through a larger anchor set of P. -/
@[instance_reducible]
def extendFrom [Finite K] (e : PinEmb P Q)
    (f : I ↪ K) (g : K ↪ J) (h : f.trans g = e.anc) :
    PinEmb (P.map f) Q where
  anc := g
  pin := e.pin
  compat := by
    change Q.mat * (QMat.select e.pin).adj = _ * ((QMat.select f).adj * P.mat)
    rw [e.compat, ← QMat.mul_assoc, ← QMat.adj_mul, QMat.select_mul, ← h]
    rfl

/-- Pad both sides by K fresh anchors. -/
@[instance_reducible]
def pad (e : PinEmb P Q) (K : Type) [Finite K] :
    PinEmb (P.map (.inl : I ↪ I ⊕ K)) (Q.map (.inl : J ↪ J ⊕ K)) :=
  (e.trans (Q.mapEmb .inl)).extendFrom .inl (e.anc.sumMap (.refl K)) rfl

variable (K : Type) [Finite K]

theorem pad_comm (e : PinEmb P Q) :
    (P.mapEmb .inl).trans (e.pad K) = e.trans (Q.mapEmb .inl) := rfl

theorem Free.pad {e : PinEmb P Q} (h : e.Free) : (e.pad K).Free :=
  (sum_inl P K).free (sum_inl Q K) (pad_comm K e).symm
    (PinEmb.ext rfl (by ext j; exact Empty.elim j)) h (free_refl _)

theorem sum_pad {H : Type} [Finite H] {e : PinEmb P Q} {f : H ↪ J}
    (hs : Split e.anc f) (hp : Function.Surjective e.pin) :
    PinSum (e.pad K) (noPin _ (f.trans .inl)) := by
  refine sum_noPin ?_ hp
  constructor
  · rintro (i | k) j
    · exact Sum.inl_injective.ne (hs.disj i j)
    · exact Sum.inr_ne_inl
  · rintro (j | k)
    · rcases hs.cover j with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · exact .inl ⟨.inl i, rfl⟩
      · exact .inr ⟨i, rfl⟩
    · exact .inl ⟨.inr k, rfl⟩

theorem select_pad (e : PinEmb P Q) :
    QMat.select (e.pad K).anc = QMat.block (QMat.select e.anc) 0 0 1 := by
  change QMat.select (fun i => Sum.map e.anc id i) = _
  hmat

end PinEmb

theorem exists_split (f : I ↪ J) [Finite J] :
    ∃ (K : Type) (_ : Fintype K) (g : K ↪ J), Split f g := by
  let V := {j : J // j ∉ Set.range f}
  refine ⟨V, Fintype.ofFinite _, ⟨_, Subtype.val_injective⟩, fun i j h => j.2 ⟨_, h⟩, ?_⟩
  intro j
  by_cases h : j ∈ Set.range f
  · exact .inl h
  · exact .inr ⟨⟨j, h⟩, rfl⟩

namespace Kit
variable [Fintype I] [Fintype J] [Fintype K]

/-- Covariance difference between two splittings is a cross term
joining the common old anchors to the fresh ones, preserving the link. -/
private theorem splits_diff {e : PinEmb P Q} {f : K ↪ J}
    (hs : Split e.anc f) (hp : Function.Surjective e.pin)
    (X : HMat J) (u : QCol J) (hz : QMat.select e.anc * u = 0) (d : ℝ) :
    let z := QMat.select e.anc * (X.mat * u)
    let Y := (X.select e.anc).aug z d
    let O := QMat.select ((fun i => Sum.inl (e.anc i)) : I → J ⊕ Unit)
    let X₁ := (PinEmb.sum_inl Q Unit).anc.block X (.scalar d)
    let X₂ := (PinEmb.sum_pad Unit hs hp).anc.block Y (X.select f)
    ∃ B : QMat I (J ⊕ Unit),
      B * O.adj = 0 ∧ B * (u.vcat (1 : QCol Unit)) = 0 ∧ X₁.mat - X₂.mat = O.adj * B + B.adj * O := by
  refine ⟨QMat.hcat
      (QMat.select e.anc * X.mat * (QMat.select f).adj * QMat.select f)
      (-(QMat.select e.anc * (X.mat * u))), ?_, ?_, ?_⟩
  · hmat [hs.orthogonal]
  · hmat [hz, hs.resolution]
  · unfold Split.block
    rw [PinEmb.select_pad]
    change (X.pull (QMat.select Sum.inl) + (HMat.scalar d).pull (QMat.select Sum.inr)).mat -
      (_ + (X.select f).pull (QMat.select (fun i => Sum.inl (f i)))).mat = _
    hmat [hs.resolution]

variable {ι : Type} [Fintype ι] {s : Kit} {Y : s.N.Ob}

/-- Unit signal on appended anchor. -/
def unitSig (I : Type) : I ⊕ Unit → Signal :=
  Sum.elim (fun _ => 0) (fun _ => .std 1)

theorem fresh_unitSig (P : Pins I) :
    (P.mapEmb .inl).Fresh (unitSig I) :=
  ⟨Function.surjective_id, fun _ => rfl⟩

theorem sigCol_unitSig :
    sigCol (unitSig I) = QMat.unitCol (.inr ()) :=
  Ind.col_probe (le_refl 0) 0

theorem unitSig_aug (X : HMat I) (z : QCol I) (d : ℝ) :
    (X.aug z d).select Sum.inl = X ∧
    QMat.select (Sum.inl : I → I ⊕ Unit) * ((X.aug z d).mat * sigCol (unitSig I)) = z := by
  rw [sigCol_unitSig]
  hmat

variable [s.RawPress] [s.PPRank] [s.PPLL]

private theorem raw_eq_unit {X : HMat J} (hx : Q.Legal X)
    {e : PinEmb P Q} {q : J → Signal} (hf : e.Fresh q)
    {Z : HMat I} (he : X.select e.anc = Z)
    {z : QCol I} (hz : QMat.select e.anc * (X.mat * sigCol q) = z)
    {d} (ha : (P.map .inl).Legal (Z.aug z d))
    {p : Pens ι (Term s P Y)} (hp : p.Nonneg) (t : ℝ) :
    s.R X q (p.map (·.lift e)) t =
      s.R (Z.aug z d) (unitSig I) (p.map (·.lift (P.mapEmb .inl))) t := by
  obtain ⟨K, _, f, hs⟩ := exists_split e.anc
  have hd : (Pins.empty Unit).Legal (.scalar d) := by
    rw [← show (Z.aug z d).select Sum.inr = .scalar d by hmat]
    exact ha.select (PinEmb.noPin _ .inr)
  have hrest : (Pins.empty K).Legal (X.select f) :=
    hx.select (PinEmb.noPin _ f)
  have hz0 : QMat.select e.anc * sigCol q = 0 := by
    exact QMat.ext fun i j => by simp [hf.zero]
  let q' := Sum.elim q (fun _ : Unit => Signal.std 1)
  have hcol : sigCol q' = (sigCol q).vcat 1 := by
    refine QMat.ext ?_
    rintro (i|j) k
    · rfl
    · cases k; cases j
      rw [sigCol_apply]
      change (Signal.std 1).q = (1 : QCol Unit) () ()
      simp [QMat.one_apply]
  have hq : q' ∘ (e.pad Unit).anc = unitSig I := by
    funext i
    rcases i with i|i
    · exact hf.zero i
    · rfl
  let g := e.trans (Q.mapEmb (.inl : J ↪ J ⊕ Unit))
  rw [← hq]
  have h₁ := PinEmb.sum_inl Q Unit
  have h₂ := PinEmb.sum_pad Unit hs hf.surj
  have hh₁ := R_spectator h₁ hx hd q' (p := p.map (·.lift e)) hp t
  have hh₂ := R_spectator h₂ ha hrest q' (p := p.map (·.lift (P.mapEmb .inl))) hp t
  refine hh₁.symm.trans (Eq.trans ?_ hh₂)
  subst Z; subst z
  obtain ⟨B, hb, hl, hdiff⟩ := splits_diff hs hf.surj X (sigCol q) hz0 d
  apply R_cross (h₁.legal hx hd) (h₂.legal ha hrest)
    (show g.Free from hf.free.trans (Q.free_mapEmb _)) B _ hb _ hdiff hp
  · rw [hcol]
    change QMat.select (fun i => Sum.inl (e.anc i)) * ((sigCol q).vcat (1 : QCol Unit)) = 0
    hmat [hz0]
  · rwa [hcol]

theorem W_unit {X : HMat I} (hx : P.Legal X) {z d}
    (ha : (P.map .inl).Legal (X.aug z d))
    {p : Pens ι (Term s P Y)} (hp : p.Nonneg) (t) :
    s.W X z p t =
      s.R (X.aug z d) (unitSig I) (p.map (·.lift (P.mapEmb .inl))) t := by
  have epsilon {p : ℝ → Prop} {x : ℝ} (h : p x) (u : ∀ y, p y → y = x) :
      Classical.epsilon p = x :=
    u _ (Classical.epsilon_spec ⟨_, h⟩)
  apply epsilon
  · intro J _ Q e v X' hf hx' he hz hb k lo fit
    rw [star_raw hx' _ hb fit k, raw_eq_unit hx' hf he hz ha hp]
  · intro w hw
    obtain ⟨J, _, Q, e, v, X', hf, hx', he, hz, hb, hm⟩ := s.exists_fresh hx z t p.mass
    obtain ⟨lo, fit⟩ := Fits.pack hp hm
    rw [hw e v X' hf hx' he hz hb 0 lo fit,
      star_raw hx' _ hb fit 0, raw_eq_unit hx' hf he hz ha hp]

theorem R_eq_W {X' : HMat J} (hx : Q.Legal X')
    {e : PinEmb P Q} {q} (hf : e.Fresh q)
    {p : Pens ι (Term s P Y)} (hp : p.Nonneg) (t) :
    s.R X' q (p.map (·.lift e)) t =
      s.W (X'.select e.anc) (QMat.select e.anc * (X'.mat * sigCol q)) p t := by
  obtain ⟨d, ha⟩ := ((hx.select e).eventually_aug
    (QMat.select e.anc * (X'.mat * sigCol q))).exists
  rw [W_unit (hx.select e) ha hp, raw_eq_unit hx hf rfl rfl ha hp]

theorem raw_W_lift [s.PPLaw] [s.PlugLaw] {X' : HMat J}
    (hx : Q.Legal X') (z') {e : PinEmb P Q} (he : e.Free)
    {p : Pens ι (Term s P Y)} (hp : p.Nonneg) (t) :
    s.W X' z' (p.map (·.lift e)) t =
      s.W (X'.select e.anc) (QMat.select e.anc * z') p t := by
  obtain ⟨d, ha⟩ := (hx.eventually_aug z').exists
  have hp' : (p.map (·.lift e)).Nonneg := hp
  have haug :
      (X'.aug z' d).select (e.pad Unit).anc =
      (X'.select e.anc).aug (QMat.select e.anc * z') d := by
    unfold HMat.select
    rw [PinEmb.select_pad]
    hmat
  have ha' := ha.select (e.pad Unit)
  rw [haug] at ha'
  rw [W_unit hx ha hp', W_unit (hx.select e) ha' hp, ← haug]
  exact R_lift ha (he.pad Unit)
    (q := unitSig I) (q' := unitSig J)
    (by rintro (i|i) <;> rfl)
    (by
      rintro (j|j) hj
      · rfl
      · exact False.elim (hj ⟨.inr _, rfl⟩))
    (p := p.map (·.lift (P.mapEmb .inl))) hp t

end Kit
end OAI.NumberTheory.BSD.RADCOM.C10
