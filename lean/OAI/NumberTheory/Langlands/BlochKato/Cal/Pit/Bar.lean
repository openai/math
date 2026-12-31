module

public import OAI.NumberTheory.Langlands.BlochKato.Cal.Pit.Keyboard

/-!
# Bars: letters of the ledger

Signals use a product ring: the word and its exact complex partner.
Corresponding payable coefficients (bars) also use a product ring:
physical word and formal coefficient. A bar may map to the desired signal
only approximately (discrepancy on complex, see alias calculus).

Matrix bars act by the duo, bus and fax gates.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Cal.Pit
open _root_.Filter

abbrev Sig (D : Hub) (k : ℕ) := D.W k × ℂ
abbrev Bar (D : Hub) (k : ℕ) := D.W k × D.R

/-- All matrix sizes. -/
abbrev Clip (m n : ℕ) (R : Type) := Matrix (Sq m) (Sq n) R

abbrev sole : Sq 1 := (0,0)

section Maps
variable (D : Hub) (k : ℕ)

def physical : Bar D k →+* D.W k := RingHom.fst ..
def script : Bar D k →+* D.R := RingHom.snd ..
def formal : Bar D k →+* D.W k := (D.red k).comp (script D k)
def actual : Bar D k →+* ℂ := D.active.comp (script D k)

def strike : Bar D k →+* Sig D k := (physical D k).prod (actual D k)
def doubled : D.R →+* Bar D k := (D.red k).prod (.id _)
def signed : D.R →+* Sig D k := (strike D k).comp (doubled D k)

end Maps


variable {m n l : ℕ}

section Scalar
variable {R : Type} [CommRing R]

def crest (n) (a : R) : Clip n n R := a • (1 : Clip n n R)

lemma crest_mul (a : R) (X : Clip m n R) : crest m a * X = a • X := by
  rw [crest,Matrix.smul_mul,Matrix.one_mul]
lemma mul_crest (a : R) (X : Clip m n R) : X * crest n a = a • X := by
  rw [crest,Matrix.mul_smul,Matrix.mul_one]

lemma crest_apply (a : R) (i j : Sq n) :
    crest n a i j = if i = j then a else 0 := by
  simp [crest,Matrix.one_apply]

lemma atom (X : Clip 1 1 R) : X = crest 1 (X sole sole) := by
  ext i j
  rw [Subsingleton.elim i sole, Subsingleton.elim j sole,crest_apply,ite_eq_left rfl]

variable {S : Type} [CommRing S] (f : R →+* S)
lemma map_crest (n) (a : R) : (crest n a).map f = crest n (f a) := by
  ext i j; rw [Matrix.map_apply,crest_apply,crest_apply]; split
  · rfl
  · exact map_zero _
lemma map_mm (X : Clip m l R) (Y : Clip l n R) :
    (X * Y).map f = X.map f * Y.map f := Matrix.ext fun _ _ => f.map_matrix_mul ..
end Scalar

variable {D : Hub} {k : ℕ}

/-- Action by duet of bar components. -/
def play : Clip m n (Bar D k) →+ ((pair D n k) →+ (pair D m k)) :=
  AddMonoidHom.mk' (fun X =>
    (flow (X.map (physical D k))).prodMap (flow (X.map (formal D k)))) (by
      intro X Y
      rw [Matrix.map_add _ (map_add _),Matrix.map_add _ (map_add _)]
      refine AddMonoidHom.ext fun _ => Prod.ext (Matrix.add_mulVec ..) (Matrix.add_mulVec ..))

lemma play_apply (X : Clip m n (Bar D k)) (i) : play X i =
    ((X.map (physical D k)).mulVec i.1,(X.map (formal D k)).mulVec i.2) := rfl

lemma play_mul (X : Clip m l (Bar D k)) (Y : Clip l n (Bar D k)) :
    (play X).comp (play Y) = play (X * Y) := by
  refine AddMonoidHom.ext fun _ => ?_
  rw [AddMonoidHom.comp_apply,play_apply,play_apply,play_apply,map_mm,map_mm]
  exact Prod.ext (Matrix.mulVec_mulVec ..) (Matrix.mulVec_mulVec ..)

lemma play_crest (n) (a : Bar D k) (i) :
    play (crest n a) i = (a.1 • i.1, (D.red k a.2) • i.2) := by
  rw [play_apply,map_crest,map_crest]
  simp only [crest,Matrix.smul_mulVec,Matrix.one_mulVec]; rfl

def doubler : mic D k →+ pair D 1 k :=
  AddMonoidHom.mk' (fun x => (fun _ => x (),fun _ => x ())) (fun _ _ => rfl)

def balancer : pair D 1 k →+ mic D k :=
  AddMonoidHom.mk' (fun x _ => x.1 sole - x.2 sole)
    (fun _ _ => funext fun _ => add_sub_add_comm ..)

def beltIn : Clip n 1 (Bar D k) →+ (mic D k →+ pair D n k) :=
  AddMonoidHom.mk' (fun X => (play X).comp doubler) (by
    intro X Y; rw [map_add]; rfl)

def beltOut : Clip 1 n (Bar D k) →+ (pair D n k →+ mic D k) :=
  AddMonoidHom.mk' (fun X => balancer.comp (play X)) (by
    intro X Y; rw [map_add]; exact AddMonoidHom.ext fun _ => map_add balancer ..)

lemma play_beltIn (X : Clip m n (Bar D k)) (Y : Clip n 1 (Bar D k)) :
    (play X).comp (beltIn Y) = beltIn (X * Y) :=
  congrArg (·.comp doubler) (play_mul X Y)

lemma beltIn_micron (X : Clip n 1 (Bar D k)) (x : D.R) :
    (beltIn X).comp (micron D k (D.red k x)) =
      beltIn (doubled D k x • X) := by
  rw [←mul_crest, ←play_beltIn]
  change (play X).comp (doubler.comp _) = _
  refine congrArg _ (AddMonoidHom.ext fun i => ?_)
  change _ = play (crest _ _) (doubler i)
  rw [play_crest]
  rfl

abbrev balance (a : Bar D k) := a.1 - D.red k a.2

lemma beltOut_in (X : Clip 1 n (Bar D k)) (Y : Clip n 1 (Bar D k)) :
    (beltOut X).comp (beltIn Y) = micron D k (balance ((X * Y) sole sole)) := by
  change balancer.comp (((play X).comp (play Y)).comp doubler) = _
  rw [play_mul]
  conv_lhs => rw [atom (X * Y)]
  refine AddMonoidHom.ext fun i => ?_
  rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,play_crest]
  refine funext fun _ => ?_
  exact (sub_mul _ _ (i ())).symm

lemma play_duo (X : Clip m n (Bar D k)) :
    (play X : _ → _) = duo (flow (X.map (physical D k))) (flow (X.map (formal D k))) := rfl

abbrev toColumn {R : Type} (X : Clip n 1 R) : Matrix (Sq n) Unit R :=
  Matrix.of fun i _ => X i sole

abbrev toRow {R : Type} (X : Clip 1 n R) : Matrix Unit (Sq n) R :=
  Matrix.of fun _ j => X sole j

lemma beltIn_bus (X : Clip n 1 (Bar D k)) :
    (beltIn X : _ → _) = bus
      (flow ((toColumn X).map (physical D k))) (flow ((toColumn X).map (formal D k))) := by
  let : Unique (Sq 1) := ⟨⟨sole⟩, fun _ => Subsingleton.elim ..⟩
  funext z
  change play X (doubler z) = _
  rw [play_apply]
  refine Prod.ext (funext fun _ => ?_) (funext fun _ => ?_)
  all_goals
    change (∑ _ : Sq 1, _) = ∑ _ : Unit, _
    rw [Fintype.sum_unique,Fintype.sum_unique]
    rfl

lemma beltOut_fax (X : Clip 1 n (Bar D k)) :
    (beltOut X : _ → _) = fax
      (flow ((toRow X).map (physical D k))) (flow ((toRow X).map (formal D k))) := rfl


end OAI.NumberTheory.Langlands.BlochKato.Cal.Pit
