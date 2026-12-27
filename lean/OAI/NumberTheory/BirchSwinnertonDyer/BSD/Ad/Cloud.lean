module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Vessel
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.BuildVessel


public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
open H2 CAT

theorem vessels (e : Env) (A : Slot) [Live A] :
    Nonempty (Vessel (e:=e) (A:=A) Program.Warm) ∧
    Nonempty (Vessel (e:=e) (A:=A) Program.Admitted) := by
  exact buildVessels

def Env.wide (e : Env) (A : Slot) [Live A] : Vessel (e:=e) (A:=A) Program.Warm :=
  (vessels e A).1.some

def Env.store (e : Env) (A : Slot) [Live A] : Vessel (e:=e) (A:=A) Program.Admitted :=
  (vessels e A).2.some

@[expose] section

/-- Cloud lattice. -/
def Cloud (e : Env) (A : Slot) [Live A] : Type 1 := (e.store A).X

namespace Cloud

variable {e : Env} {A B C : Slot} [Live A] [Live B] [Live C]

instance : Lattice (Cloud e A) := (e.store A).lattice
instance : Zero (Cloud e A) := (e.store A).zero
instance : Shifted (Cloud e A) := (e.store A).shifted
instance : MetricSpace (Cloud e A) := (e.store A).metric
instance : Based (Cloud e A) := (e.store A).based
instance : Loose (Cloud e A) := (e.store A).loose
instance : Tight (Cloud e A) := (e.store A).tight
instance : CompleteSpace (Cloud e A) := (e.store A).complete
instance : CAT0 (Cloud e A) := (e.store A).cat

@[simp] theorem mass_eq : mass (Cloud e A) = 1 := (e.store A).mass_one

def ofProg (x : Program e A) : Cloud e A := (e.store A).take x

@[simp] theorem ofProg_zero : ofProg (0 : Program e A) = 0 := (e.store A).take_zero

variable {x y : Program e A}

theorem ofProg_sup (hx : x.Admitted) (hy : y.Admitted) :
    ofProg (x ⊔ y) = ofProg x ⊔ ofProg y := (e.store A).take_sup hx hy

theorem ofProg_inf (hx : x.Admitted) (hy : y.Admitted) :
    ofProg (x ⊓ y) = ofProg x ⊓ ofProg y := (e.store A).take_inf hx hy

theorem ofProg_shift (hx : x.Admitted) (t) :
    ofProg (x.shift t) = shift t (ofProg x) := (e.store A).take_shift t hx

theorem vol_ofProg (hx : x.Admitted) :
    e.cash (vol (ofProg x)) = x.v A.own := (e.store A).vol_take hx

theorem dense_ofProg : Dense (ofProg '' {x : Program e A | x.Admitted}) :=
  (e.store A).dense

open _root_.Filter Filter Topology

instance : Inhabited (Cloud e A) := ⟨0⟩

/-- A presentation by convergent sequence. -/
structure Approaches (x : ℕ → Program e A) (X : Cloud e A) : Prop where
  ok : ∀ n, (x n).Admitted
  limit : Tendsto (fun n => ofProg (x n)) atTop (𝓝 X)

theorem approaches_const (hx : x.Admitted) :
    Approaches (fun _ => x) (ofProg x) := ⟨fun _ => hx, tendsto_const_nhds⟩

theorem exists_approaches (X : Cloud e A) : ∃ x, Approaches x X := by
  obtain ⟨u, hu, h⟩ := mem_closure_iff_seq_limit.mp (dense_ofProg X)
  choose x hx he using hu
  exact ⟨x, hx, h.congr (fun n => (he n).symm)⟩

def seq (X : Cloud e A) := (exists_approaches X).choose

theorem approaches (X : Cloud e A) : Approaches X.seq X := (exists_approaches X).choose_spec

/-- Extend an operation to completion (when possible). -/
def byLim (f : Program e A → Program e B → Program e C)
    (X : Cloud e A) (Y : Cloud e B) : Cloud e C :=
  limUnder atTop fun n : ℕ => ofProg (f (X.seq n) (Y.seq n))

/-- Tensor product, exact in the cloud completion. -/
def ten : Cloud e A → Cloud e B → Cloud e (A * B) := byLim Program.ten

/-- Direct sum (for peers). -/
def sum : Cloud e A → Cloud e B → Cloud e (A + B) := byLim Program.sum

/-- GL action (when ready). -/
def act (u : BasisChange B A) (X : Cloud e A) : Cloud e B :=
  byLim (fun x _ => Program.push u.mat x) X X

/-- Permute labels. -/
def perm (s : H.Row.Reindex A B) := act (e:=e) (.perm s)

/-- Amplification (right tensor). -/
def amp (X : Cloud e A) (I : Slot) [Live I] : Cloud e (A * I) := X.ten 0

/-- Universal lattice receiving X through f and containing Y
(when operator admissible). -/
def extend (X : Cloud e A) (f : Op B A) (Y : Cloud e B) : Cloud e B :=
  byLim (fun x y => x.extend f y) X Y

/-- Dual operation, cutting X to carry through f to Y. -/
def cut (X : Cloud e A) (f : Op B A) (Y : Cloud e B) : Cloud e A :=
  byLim (fun x y => x.cut f y) X Y

/-- Leak, normalized to TARGET dimension B. -/
def leak (X : Cloud e A) (f : Op B A) (Y : Cloud e B) : ℝ :=
  vol (X.extend f Y) - vol Y

/-- Operator carries X to Y (includes size comparability and admissibility). -/
structure Carry (X : Cloud e A) (f : Op B A) (Y : Cloud e B) : Prop where
  admits : e.Admits f
  eq : X.extend f Y = Y

end Cloud

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
