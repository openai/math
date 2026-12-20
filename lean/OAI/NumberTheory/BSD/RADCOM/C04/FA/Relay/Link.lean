module
public import OAI.NumberTheory.BSD.RADCOM.C04.Lift.Outer
public import OAI.NumberTheory.BSD.RADCOM.C03.Quotient.Defs
import OAI.NumberTheory.BSD.RADCOM.Hub.Trim.API
import OAI.NumberTheory.BSD.RADCOM.C03.Limit.Relax
import OAI.NumberTheory.BSD.RADCOM.C03.Limit.Admissible
import OAI.NumberTheory.BSD.RADCOM.C03.Limit.BArr
import OAI.NumberTheory.BSD.RADCOM.C03.Lit.Part
import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Places
import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Spec.Basic

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C04.FA.Relay

open Sheet Coh Filter OAI.NumberTheory.HeckeWeil.AR
open scoped Topology

variable {ι : Type} [UPTheory] {U : Ultrafilter ι}
variable {W : ι → Coh} [∀ i, (W i).Zonal]
variable {V T : Coh} [V.Zonal] [T.Zonal]

variable (L : Coh.Limit U W V) (F : T.Strong V)

/-- A neutral bundle link, lifted to T. -/
structure Link (A : ∀ i, (W i).C.Ob) where
  tgt : T.C.Ob
  g : L.g.UPLink
  pass : L.Pass A g (F.c.ob tgt)
  src_neutral : ∀ᶠ i in U, (W i).Neutral (A i)

namespace Link

-- Keep uniform Zonal context for the link API also in lemmas not needing the places.
set_option linter.unusedSectionVars false

theorem exists_link [FreeUl U] [T.Dense] [T.Trimmed] [F.Trim]
    (A : ∀ i, (W i).C.Ob)
    (n : ∀ᶠ i in U, (W i).Neutral (A i))
    (bdd : ∃ r, ∀ᶠ i in U, (W i).r (A i) ≤ r) :
    Nonempty (Link L F A) := by
  have h := Adm.of_neutral n bdd
  let g := L.g.upLink h.fits
  obtain ⟨B,p⟩ := L.passLaw.exists_pass h g (Eventually.of_forall fun _ => rfl)
  obtain ⟨t,rfl⟩ := Strong.Trim.surj (F := F) B
  exact ⟨⟨t,g,p,n⟩⟩

variable {L F} {A B D : ∀ i, (W i).C.Ob}
variable {a : Link L F A} {b : Link L F B}

def blink (a : Link L F A) : L.BLink :=
  ⟨A, F.c.ob a.tgt, a.g, a.pass⟩

lemma rank (a : Link L F A) :
    Tendsto (fun i => (W i).r (A i)) U (𝓝 (T.r a.tgt)) := by
  rw [← F.r]
  exact a.blink.r

lemma neutral [FreeUl U]
    (a : Link L F A) : T.Neutral a.tgt := by
  have h : V.Neutral (F.c.ob a.tgt) := a.blink.neutral a.src_neutral
  -- As in Hub.Trim.API (also C03.Strong.Neutral).
  refine ⟨F.bundle_iff.mp h.bundle, by rw [← F.d, h.eq, zero_mul], fun {X} x => ?_⟩
  rw [← F.deg x, zero_mul]
  exact h.le (F.reg x)

/-- Paired regular cuts, no recovery required. -/
structure Cut (a : Link L F A) (X : ∀ i, (W i).G.Cut) (x : T.G.Cut) : Prop where
  src : ∀ᶠ i in U, (W i).Reg (A i) (X i)
  reg : T.Reg a.tgt x
  cut : a.g.Cut X (F.g.cut x)

variable {X Y : ∀ i, (W i).G.Cut} {x y : T.G.Cut}

lemma Cut.codim (h : a.Cut X x) :
    Tendsto (fun i => ((W i).η.ob (A i)).codim (X i)) U
      (𝓝 ((T.η.ob a.tgt).codim x)) := by
  unfold Ob.codim
  rw [← F.len_cut h.reg.le]
  exact a.rank.sub h.cut.len

lemma Cut.congr (h : a.Cut X x) (e : ∀ᶠ i in U, X i = Y i) : a.Cut Y x :=
  ⟨(h.src.and e).mono fun _ ⟨r,p⟩ => p ▸ r, h.reg, h.cut.congr e⟩

lemma Cut.le (h : a.Cut X x) (k : a.Cut Y y) (e : ∀ᶠ i in U, X i ≤ Y i) : x ≤ y :=
  (F.g.cut_le_cutT h.reg.le k.reg.le).mp (h.cut.mono k.cut e)

lemma Cut.sup (h : a.Cut X x) (k : a.Cut Y y) :
    a.Cut (fun i => X i ⊔ Y i) (x ⊔ y) := by
  refine ⟨(h.src.and k.src).mono fun _ p => p.1.sup p.2, h.reg.sup k.reg, ?_⟩
  rw [F.g.cut_sup]
  exact h.cut.sup k.cut

lemma Cut.inf (h : a.Cut X x) (k : a.Cut Y y) :
    a.Cut (fun i => X i ⊓ Y i) (x ⊓ y) := by
  refine ⟨(h.src.and k.src).mono fun _ p => p.1.inf p.2, h.reg.inf k.reg, ?_⟩
  rw [F.g.cut_infT h.reg.le k.reg.le]
  exact h.cut.inf k.cut

variable [FreeUl U]

lemma full (a : Link L F A) :
    a.Cut (fun i => ((W i).η.ob (A i)).full) (T.η.ob a.tgt).full := by
  refine ⟨a.src_neutral.mono fun _ h => h.bundle.reg_full, a.neutral.bundle.reg_full, ?_⟩
  rw [F.g.cut_fullT, ← F.eta_ob]
  change a.blink.g.Cut _ (V.η.ob a.blink.tgt).full
  rw [a.blink.eta_tgt]
  refine (Sheet.Map.UPLink.Cut.full _).congr ?_
  exact a.blink.eta_src.mono fun _ e => congrArg Ob.full e.symm

private lemma relax {t : V.G.Cut} (h : a.g.Cut X t)
    (src : ∀ᶠ i in U, (W i).Reg (A i) (X i))
    {f : ι → ℝ} {d : ℝ}
    (bound : ∀ᶠ i in U, (W i).qdeg (A i) (X i) ≤ f i)
    (tend : Tendsto f U (𝓝 d)) :
    V.Reg (F.c.ob a.tgt) t ∧ -d ≤ V.deg (F.c.ob a.tgt) t := by
  refine a.blink.lower_bound h src tend.neg ?_
  filter_upwards [bound, a.src_neutral] with i hi n
  rw [qdeg, n.eq, zero_sub] at hi
  exact neg_le.mp hi

lemma Cut.cost (h : a.Cut X x) {f : ι → ℝ} {d : ℝ}
    (bound : ∀ᶠ i in U, (W i).qdeg (A i) (X i) ≤ f i)
    (tend : Tendsto f U (𝓝 d)) :
    T.qdeg a.tgt x ≤ d := by
  rw [qdeg, a.neutral.eq, zero_sub, ← F.deg h.reg]
  exact neg_le.mp (relax h.cut h.src bound tend).2

lemma exists_cut [T.Dense] [T.Trimmed] [F.Trim] (a : Link L F A)
    (src : ∀ᶠ i in U, (W i).Reg (A i) (X i))
    {M : ℝ} (bound : ∀ᶠ i in U, (W i).qdeg (A i) (X i) ≤ M) :
    ∃ x, a.Cut X x := by
  have h : a.g.Cut X (a.g.cut X) :=
    a.blink.cut_self (src.mono fun _ r => r.toHost)
  obtain ⟨x,r,e⟩ := F.liftReg (relax h src bound tendsto_const_nhds).1
  exact ⟨x,src,r,by rw [e]; exact h⟩

section Arrows

def arr (a : Link L F A) (b : Link L F B) (f : ∀ i, (W i).C.Arr) : T.C.Arr :=
  F.c.liftArr a.tgt b.tgt (a.blink.arr b.blink f)

lemma arr_on (a : Link L F A) (b : Link L F B) (f) : a.arr b f :ₒ a.tgt ⟶ b.tgt :=
  ⟨F.c.src_liftArr _ _ _, F.c.tgt_liftArr _ _ _⟩

variable [T.Dense] [T.Trimmed] [F.Trim]
variable {f g h : ∀ i, (W i).C.Arr}

private lemma arr_self (a : Link L F A) (b : Link L F B)
    (hf : ∀ᶠ i in U, f i :ₒ A i ⟶ B i) :
    a.blink.Arr b.blink f (F.c.arr (a.arr b f)) := by
  have p := a.blink.arr_self b.blink hf
  rw [arr, F.c.arr_liftArrT p.on]
  exact p

private lemma arr_eq {k : T.C.Arr} (hk : k :ₒ a.tgt ⟶ b.tgt)
    (hf : a.blink.Arr b.blink f (F.c.arr k)) :
    a.arr b f = k := by
  have t := a.arr_on b f
  exact (F.c.arr_injT (by wt)).mp ((a.arr_self b hf.host).unique hf)

lemma arr_id (a : Link L F A) (e : ∀ᶠ i in U, f i = (A i).id) :
    a.arr a f = a.tgt.id := by
  apply arr_eq (by wt)
  rw [F.c.arr_idT]
  exact (Ultra.BLink.Arr.id a.blink).congr (e.mono fun _ p => p.symm)

lemma arr_comp (a : Link L F A) (b : Link L F B) (d : Link L F D)
    (hf : ∀ᶠ i in U, f i :ₒ A i ⟶ B i)
    (hg : ∀ᶠ i in U, g i :ₒ B i ⟶ D i)
    (e : ∀ᶠ i in U, h i = g i ⊚ f i) :
    a.arr d h = b.arr d g ⊚ a.arr b f := by
  have t := a.arr_on b f
  have t' := b.arr_on d g
  apply arr_eq (by wt)
  rwₒ [F.c.arr_compT]
  exact ((b.arr_self d hg).comp (a.arr_self b hf)).congr (e.mono fun _ p => p.symm)

lemma arr_mono (a : Link L F A) (b : Link L F B)
    (hf : ∀ᶠ i in U, f i :ₒ A i ⟶ B i)
    (m : ∀ᶠ i in U, ((W i).η.arr (f i)).Mono) :
    (T.η.arr (a.arr b f)).Mono := by
  rw [← F.g.mono_arr_iffT, ← F.eta_arr]
  exact (a.arr_self b hf).eta.mono m

lemma Cut.map_le (hx : a.Cut X x) (hy : b.Cut Y y)
    (hf : ∀ᶠ i in U, f i :ₒ A i ⟶ B i)
    (e : ∀ᶠ i in U, ((W i).η.arr (f i)).map (X i) ≤ Y i) :
    (T.η.arr (a.arr b f)).map x ≤ y := by
  have t := a.arr_on b f
  have h := hx.reg.le
  apply (F.g.cut_le_cutT (by wt) hy.reg.le).mp
  rwₒ [F.g.cut_mapT, ← F.eta_arr]
  exact ((a.arr_self b hf).eta.map hx.cut).mono hy.cut e

end Arrows

section Local

variable [L.Here] [F.Zonal] [T.Dense] [T.Trimmed] [F.Trim]
variable {p : RP} {z : ℝ}

lemma Cut.apart (hx : a.Cut X x) (hy : a.Cut Y y) (hz : 0 < z)
    (h : ∀ᶠ i in U, ((W i).place p).spec z (A i) (X i) ⊔
      ((W i).place p).spec z (A i) (Y i) = (((W i).place p).red z (A i)).full) :
    (T.place p).spec z a.tgt x ⊔ (T.place p).spec z a.tgt y =
      ((T.place p).red z a.tgt).full := by
  apply (F.c.cut_injT (sup_le ((hx.reg.dom _).spec_le hz.le)
    ((hy.reg.dom _).spec_le hz.le)) le_rfl).mp
  rw [F.c.cut_sup, F.c.cut_fullT,
    (F.place p).spec hz.le hx.reg.toHost, (F.place p).spec hz.le hy.reg.toHost,
    (F.place p).toPlaces.red]
  exact (((L.place p).spec hz.le a.blink hx.cut).sup
    ((L.place p).spec hz.le a.blink hy.cut)).eq_of (Ultra.TLink.Cut.full _) h

lemma Cut.under [L.Parts] (hx : a.Cut X x) (hy : a.Cut Y y)
    (s : Zone p) (hz : 0 < z)
    (h : ∀ᶠ i in U, (W i).part s (((W i).place p).red z (A i))
      (((W i).place p).spec z (A i) (X i)) ≤ ((W i).place p).spec z (A i) (Y i)) :
    T.part s ((T.place p).red z a.tgt) ((T.place p).spec z a.tgt x) ≤
      (T.place p).spec z a.tgt y := by
  apply (F.c.cut_le_cutT (T.part_le_full _ _ _) ((hy.reg.dom _).spec_le hz.le)).mp
  -- Part maps as in C03.Lit.Comp.
  have hx' := (hx.reg.dom (T.place p)).spec_le hz.le
  unfold Coh.part
  rwₒ [F.c.cut_mapT, F.project s ((T.place p).local_red hz.le _),
    (F.place p).spec hz.le hx.reg.toHost, (F.place p).spec hz.le hy.reg.toHost,
    (F.place p).toPlaces.red]
  exact (((L.place p).spec hz.le a.blink hx.cut).part s).mono
    ((L.place p).spec hz.le a.blink hy.cut) h

end Local
end Link
end OAI.NumberTheory.BSD.RADCOM.C04.FA.Relay
