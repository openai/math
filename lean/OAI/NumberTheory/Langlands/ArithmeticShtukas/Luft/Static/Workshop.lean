module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Luft.Static.Scoop
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Luft.Drum
public import OAI.NumberTheory.Langlands.Cloud.CloudArmor
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mitten.Resize
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Wealth

/-!
# Simultaneous preparation on the display

Use a rotor on the underlying wires (before centering). By
`Mitten.static_rotor` it's also a rotor on each actual component.
Now expose it by bank isomorphisms on the actual components; static
assembly preserves all identities and gives exposure in the actor.
This provides funds (`joint`) before trimming.
Payouts are simpler; again choose sections componentwise.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Luft.Static

open Display
open LatticeModifications PIT Insert
open scoped Ac

section
variable (C : Cloud)

abbrev Rake (X : C.N) := C.W.Mat (tUnit _) X

def Paid {X : C.N} (v : Spigot X) (g : Rake C X) :=
  ∃ (i : Rake C v.carrier) (o : C.W.Mat v.carrier (tUnit _)),
    g = (i ≫ₐ C.W.wire.map v.val ≫ₐ C.R.active.wl X o ≫ₐ C.W.wire.map (tRUnit X).hom) ∧
    i.IsIso ∧ o.IsIso

variable [QLinear C.C] {X : C.N} {v : Spigot X}

private theorem financed {g} (h : Paid C v g) (m : v.Rotor C.W.rank)
    {J : Type} [Fintype J] {Y : J → C.N} (a : Cable Y X) :
    Fund (B := C.bench) (X := Y) (fun j => g ≫ₐ C.W.wire.map (a.proj j)) :=
  ⟨X,a.map C.intoCenter.F.toAF,Mitten.centered C v,g,
    Mitten.centered_rotor C m,h,fun _ => rfl⟩

private theorem funded (m : v.Rotor C.W.rank)
    {r} (hr : C.S.Bank r) :
    ∃ g, Paid C v g ∧ C.R.stored.Supports r g :=
  exposes_bank (B := C.bench) hr (Mitten.centered C v).val m.rank m.rank

end

variable [Serre.Available.{0}] [Brew] [Blend]
    {I L : Type} {U : UFrame I} {V : UFrame L}
    {D : DiskChart} {B : Cloud} [B.Central] [Abel B.C.op]
    {S : Slots B D V} {a : Band D}
    (R : Rig S a U) [Abel R.actor.C.op]

private theorem paid (X : R.actor.op.N) (v : Spigot X) {g : Parts R (tUnit _) X}
    (h : ∀ i, Paid B.op (Mitten.part U R i v) (g i)) :
    Paid R.actor.op v (scoop R g) := by
  choose t o e ti oi using h
  refine ⟨_,_,?_,scoop_iso R t ti,scoop_iso R o oi⟩
  erw [← scoop_wire, ← scoop_wl, ← scoop_wire, ← scoop_seq, ← scoop_seq, ← scoop_seq]
  exact congrArg _ (funext e)

variable [QLinear R.actor.op.C] [QLinear B.op.C]

@[instance_reducible]
def drum : Drum R.actor.op.bench B.op.bench I where
  part X i := each R i X
  arrow := scoop R
  slot {X} := scoop R (X := tUnit _) (Y := X)

set_option backward.isDefEq.respectTransparency.types false in
private theorem joint (s : Spigot.Supply B.op.W.rank)
    {r : I → B.S.Region} (hr : ∀ i, B.S.Bank (r i))
    {J : Type} [Fintype J] (X : J → R.actor.op.N) :
    ∃ c : ∀ i j, Coin B.op.bench (each R i (X j)),
      (∀ i, Fund (c i)) ∧ Fund (fun j => (drum R).slot (X := X j) fun i => c i j) ∧
      (∀ i j, B.op.R.stored.Supports (r i) (c i j)) := by
  let Q := bipro X
  let a := Cable.bp X
  obtain ⟨v,m,n⟩ := Mitten.static_rotor U R s Q
  choose g e l using fun i => funded B.op (n i) (hr i)
  refine ⟨_,(fun i => financed B.op (e i) (n i) (a.map (each R i))),?_,
    fun i j => (l i).seq (B.op.R.stored.supports_passive ..)⟩
  convert financed R.actor.op (paid R _ _ e) m a using 1
  funext j
  rw [← scoop_wire]
  exact scoop_seq R (X := tUnit _) (Y := Q) (Z := X j) g
    (fun i => B.op.W.wire.map ((each R i).map (a.proj j)))

omit [Serre.Available] [Brew] [Blend] in
private theorem bank (S : Store.{0}) {r} (h : (U.store fun _ => S).Bank r) :
    ∃ v, U.cls v = r ∧ ∀ i, S.Bank (v i) := by
  classical
  obtain ⟨v,rfl⟩ := U.cls_surjective r
  exact ⟨fun i => if S.Bank (v i) then v i else ⊤,
    U.cls_eq.mpr (((U.store_bank _ v).mp h).mono fun _ hi => ite_eq_left hi),
    fun i => by dsimp; split; exact ‹_›; exact S.bank_top⟩

theorem full (h : Moves R) (s : Spigot.Supply B.op.W.rank) : (drum R).Full U where
  rank X := U.tendsto_brew_rank _ (show R.actor.op.N from X).unop
  create {f x} hx hf := by
    choose Y q using fun i => B.W.has_rank _ (hf i)
    let Z := U.feed (fun _ => B) Y
      ⟨x+1,(hx.eventually (ge_mem_nhds (lt_add_one _))).mono fun i => le_trans (q i).le⟩
    exact ⟨Z.op,tendsto_nhds_unique (U.tendsto_brew_rank _ Z) (hx.congr fun i => (q i).symm),q⟩
  funds X _ hr := by
    obtain ⟨v,rfl,hv⟩ := bank B.S hr
    obtain ⟨c,p,q,e⟩ := joint R s hv X
    exact ⟨c,p,q,fun j => scoop_supports R (X := tUnit _) (Y := X j) h (fun i => e i j)⟩
  spray {X Z n _} hr k := by
    obtain ⟨v,rfl,hv⟩ := bank B.S hr
    choose p e t using fun i => payouts (hv i) (k i)
    refine ⟨p,t,?_,fun j => scoop_supports R (X := Z) (Y := X) h (fun i => e i j)⟩
    choose a b c using t
    refine ⟨fun j => scoop R (X := X) (Y := Z) (fun i => a i j), fun j => ?_, fun j l ne => ?_⟩
    · exact (scoop_seq R (fun i => a i j) (fun i => p i j)).symm.trans
        ((congrArg _ (funext fun i => b i j)).trans (scoop_aid R))
    · exact (scoop_seq R (fun i => a i j) (fun i => p i l)).symm.trans
        ((congrArg _ (funext fun i => c i j l ne)).trans (scoop_zero R))

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Luft.Static
