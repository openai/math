module
public import OAI.NumberTheory.Beal.ProbeCalculus.TensorAction
public import OAI.NumberTheory.Beal.ProbeCalculus.SeriesProducts
import all OAI.NumberTheory.Beal.ProbeCalculus.Definitions
import all OAI.NumberTheory.Beal.ProbeCalculus.TensorAction

public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Cone Filter
attribute [local instance] Cone.costs

variable {ι κ : Type} (u : Ultrafilter ι) {v : Ultrafilter κ}

variable {L : ι → Series v}
variable {X Y : ι → κ → Type} {A : ∀ i j, Env (X i j)} {B : ∀ i j, Env (Y i j)}
variable {I J : Sector}

namespace Probe

variable [∀ i j, Finite (X i j)] [∀ i j, AddCommGroup (X i j)]
    [∀ i j, Finite (Y i j)] [∀ i j, AddCommGroup (Y i j)]
variable (P Q : ∀ i, Probe (L i) I (X i))

def pack (P : ∀ i, Probe (L i) I (X i)) :
    Probe (Series.pack u L) I (fun z => X z.1 z.2) :=
  Internal.Probe.pack u P

theorem len_pack : (pack u P).len = Asymptotic.pack u v (fun i => (P i).len) :=
  Internal.Probe.len_pack u P

theorem defect_pack :
    (pack u P).defect (pack u Q) = Asymptotic.pack u v (fun i => (P i).defect (Q i)) :=
  Internal.Probe.defect_pack u P Q

theorem pack_sup : pack u (fun i => P i ⊔ Q i) = pack u P ⊔ pack u Q :=
  Internal.Probe.pack_sup u P Q

theorem pack_inf : pack u (fun i => P i ⊓ Q i) = pack u P ⊓ pack u Q :=
  Internal.Probe.pack_inf u P Q

theorem pack_tapSeq (a : ι → κ → Plane) :
    pack u (fun i => (tapSeq (a i) : Probe (L i) I (X i))) =
      tapSeq (fun z => a z.1 z.2) :=
  Internal.Probe.pack_tapSeq u a

theorem pack_tap (a : Plane) :
    pack u (fun i => (tap a : Probe (L i) I (X i))) = tap a :=
  Internal.Probe.pack_tap u a

theorem pack_shiftSeq (a : ι → κ → Plane) :
    pack u (fun i => (P i).shiftSeq (a i)) = (pack u P).shiftSeq (fun z => a z.1 z.2) :=
  Internal.Probe.pack_shiftSeq u P a

theorem pack_shift (a : Plane) :
    pack u (fun i => (P i).shift a) = (pack u P).shift a :=
  Internal.Probe.pack_shift u P a

theorem pack_pull (a : Plane) (f : ∀ i j, Y i j →+ X i j) :
    pack u (fun i => (P i).pull a (f i)) = (pack u P).pull a (fun z => f z.1 z.2) :=
  Internal.Probe.pack_pull u P a f

theorem pack_transfer (R : ∀ i, Probe (L i) I (Y i)) (f : ∀ i j, Y i j →+ X i j) :
    pack u (fun i => (P i).transfer (f i) (R i)) =
      (pack u P).transfer (fun z => f z.1 z.2) (pack u R) :=
  Internal.Probe.pack_transfer u P R f

theorem pack_prod (R : ∀ i, Probe (L i) I (Y i)) :
    pack u (fun i => (P i).prod (R i)) = (pack u P).prod (pack u R) :=
  Internal.Probe.pack_prod u P R

theorem pack_res (h : J ≤ I) :
    pack u (fun i => (P i).res J) = (pack u P).res J :=
  Internal.Probe.pack_res u P h

theorem pack_focus (a : Plane) (h : I ≤ J) :
    pack u (fun i => (P i).focus J a) = (pack u P).focus J a :=
  Internal.Probe.pack_focus u P a h

theorem pack_mask (a b : Plane) (h : J ≤ I) :
    pack u (fun i => (mask J a b : Probe (L i) I (X i))) = mask J a b :=
  Internal.Probe.pack_mask u a b h

theorem pack_pi {μ : Type} [Finite μ] {X : μ → ι → κ → Type}
    [∀ k i j, Finite (X k i j)] [∀ k i j, AddCommGroup (X k i j)]
    (P : ∀ k i, Probe (L i) I (X k i)) :
    pack u (fun i => pi (fun k => P k i)) = pi (fun k => pack u (P k)) :=
  Internal.Probe.pack_pi u P

variable {u P Q}

theorem pack_mono (h : ∀ᶠ i in u, P i ≤ Q i) : pack u P ≤ pack u Q :=
  Internal.Probe.pack_mono h

theorem pack_congr (h : ∀ᶠ i in u, P i = Q i) : pack u P = pack u Q :=
  Internal.Probe.pack_congr h

theorem pack_ofBody (I : Sector) {b : ∀ i j, Body ((L i).lab j) (X i j)}
    (h : ∀ᶠ i in u, Valid (L i) (b i)) :
    pack u (fun i => ofBody (L i) I (b i)) =
      ofBody (Series.pack u L) I (fun z => b z.1 z.2) :=
  Internal.Probe.pack_ofBody I h

end Probe

namespace Read

variable [∀ i j, Finite (X i j)] [∀ i j, Nonempty (X i j)]
variable (R S : ∀ i, Read (L i) (A i))

def pack (R : ∀ i, Read (L i) (A i)) :
    Read (Series.pack u L) (fun z => A z.1 z.2) :=
  Internal.Read.pack u R

theorem cost_pack : (pack u R).cost = Asymptotic.pack u v (fun i => (R i).cost) :=
  Internal.Read.cost_pack u R

theorem pack_sup : pack u (fun i => R i ⊔ S i) = pack u R ⊔ pack u S :=
  Internal.Read.pack_sup u R S

theorem pack_bot : pack u (fun i => (⊥ : Read (L i) (A i))) = ⊥ :=
  Internal.Read.pack_bot u

theorem pack_finset_sup {μ : Type*} (s : Finset μ) (R : μ → ∀ i, Read (L i) (A i)) :
    pack u (fun i => s.sup (fun k => R k i)) = s.sup (fun k => pack u (R k)) :=
  Internal.Read.pack_finset_sup u s R

theorem pack_tapSeq (a : ι → κ → Plane) (f : ∀ i j, X i j → Y i j) :
    pack u (fun i => (tapSeq (a i) (f i) : Read (L i) (A i))) =
      tapSeq (fun z : ι × κ => a z.1 z.2) (fun z : ι × κ => f z.1 z.2) :=
  Internal.Read.pack_tapSeq u a f

theorem pack_tap (a : Plane) (f : ∀ i j, X i j → Y i j) :
    pack u (fun i => (tap a (f i) : Read (L i) (A i))) =
      tap a (fun z : ι × κ => f z.1 z.2) :=
  Internal.Read.pack_tap u a f

theorem pack_raise {t : ℝ} (ht : 0 ≤ t) :
    pack u (fun i => (R i).raise t) = (pack u R).raise t :=
  Internal.Read.pack_raise u R ht

variable {u}

theorem pack_read [∀ i j, Finite (Y i j)] [∀ i j, AddCommGroup (Y i j)]
    (P : ∀ i, Probe (L i) I (Y i))
    {f : ∀ i j, X i j → Y i j}
    (hf : ∀ᶠ i in u, ∀ᶠ j in v, (A i j).Typed I (f i j)) :
    pack u (fun i => ((P i).read (f i) : Read (L i) (A i))) =
      (Probe.pack u P).read (fun z => f z.1 z.2) :=
  Internal.Read.pack_read P hf

theorem pack_comap [∀ i j, Finite (Y i j)] [∀ i j, Nonempty (Y i j)]
    {f : ∀ i j, Y i j → X i j}
    (hf : ∀ᶠ i in u, ∀ᶠ j in v, (B i j).Local (A i j) (f i j)) :
    pack u (fun i => ((R i).comap (f i) : Read (L i) (B i))) =
      (pack u R).comap (fun z => f z.1 z.2) :=
  Internal.Read.pack_comap R hf

variable {R S}

theorem ub_pack {d : ι → Asymptotic v}
    (h : ∀ᶠ i in u, (R i).UB (S i) (d i)) :
    (pack u R).UB (pack u S) (Asymptotic.pack u v d) :=
  Internal.Read.ub_pack h

theorem pack_mono (h : ∀ᶠ i in u, R i ≤ S i) : pack u R ≤ pack u S :=
  Internal.Read.pack_mono h

theorem pack_congr (h : ∀ᶠ i in u, R i = S i) : pack u R = pack u S :=
  Internal.Read.pack_congr h

theorem interp_pack {Rm : ∀ i, Read (L i) (A i)} {t : ℝ}
    (h : ∀ᶠ i in u, Interp t (R i) (S i) (Rm i)) :
    Interp t (pack u R) (pack u S) (pack u Rm) :=
  Internal.Read.interp_pack h

theorem realizes_pack {b : ∀ i j, Body ((L i).lab j) (X i j)}
    (h : ∀ᶠ i in u, (R i).Realizes (b i)) :
    (pack u R).Realizes (fun z => b z.1 z.2) :=
  Internal.Read.realizes_pack h

end Read
end OAI.NumberTheory.Beal.ProbeCalculus
