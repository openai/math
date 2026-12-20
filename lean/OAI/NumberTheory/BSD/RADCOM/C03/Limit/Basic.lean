module
public import OAI.NumberTheory.BSD.RADCOM.C03.Limit.Defs
public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.LinkCut

/-!
# Basic API for bundle links and torsion-cut limits

See also `BArr`, `TArr` for arrows.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.Ultra
open Sheet Filter Topology

variable {ι : Type*} [Small.{1} ι] [UPTheory]
variable {U : Ultrafilter ι} {W : ι → Coh} {V : Coh} {L : Ultra U W V}

section
variable {A A' : ∀ i, (W i).C.Ob} {B B' : V.C.Ob} {l : L.g.UPLink}

omit [Small.{1} ι] [UPTheory] in
theorem _root_.OAI.NumberTheory.BSD.RADCOM.Coh.Adm.congr (h : Adm U W A) (e : ∀ᶠ i in U, A i = A' i) : Adm U W A' := by
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [h.bundle,e] with i ha hi using hi ▸ ha
  · obtain ⟨C, hC⟩ := h.ui.1
    refine ⟨C, ?_⟩
    filter_upwards [hC,e] with i ha hi using hi ▸ ha
  · intro ε hε
    obtain ⟨t, ht⟩ := h.ui.2 ε hε
    refine ⟨t, ?_⟩
    filter_upwards [ht,e] with i ha hi using hi ▸ ha

section
variable [L.BundleLaws]

theorem Pass.unique (h : L.Pass A l B) (k : L.Pass A l B') : B = B' :=
  BundleLaws.unique h k (.of_forall fun _ => rfl)

theorem Pass.congr (h : L.Pass A l B) (e : ∀ᶠ i in U, A i = A' i) : L.Pass A' l B := by
  obtain ⟨adm,ty,_⟩ := L.passLaw.typed h
  obtain ⟨B',k⟩ := L.passLaw.exists_pass (adm.congr e) l (by
    filter_upwards [ty,e] with i ha hi using hi ▸ ha)
  rwa [BundleLaws.unique h k e]

theorem Pass.eq_of (h : L.Pass A l B) (k : L.Pass A' l B') (e : ∀ᶠ i in U, A i = A' i) :
    B = B' :=
  BundleLaws.unique h k e

end

namespace BLink
variable (a : L.BLink)
variable {X X' : ∀ i, (W i).G.Cut} {Y : V.G.Cut}

theorem r : Tendsto (fun i => (W i).r (a.src i)) U (𝓝 (V.r a.tgt)) := by
  unfold Coh.r
  rw [a.eta_tgt]
  apply a.g.rk.congr'
  filter_upwards [a.eta_src] with i hi
  rw [hi]

theorem cut_self (h : ∀ᶠ i in U, (W i).Host (a.src i) (X i)) : a.g.Cut X (a.g.cut X) :=
  a.g.cut_self (by
    filter_upwards [h,a.eta_src] with i hx hi
    rw [← hi]
    exact hx.le)

theorem host_cut (X : ∀ i, (W i).G.Cut) : V.Host a.tgt (a.g.cut X) :=
  ⟨a.bundle_tgt, a.eta_tgt.symm ▸ a.g.cut_le_full _⟩

theorem cut_surj (h : V.Host a.tgt Y) : ∃ X, a.g.Cut X Y :=
  a.g.cut_surj (by rw [← a.eta_tgt]; exact h.le)

theorem host_src (h : a.g.Cut X Y) : ∀ᶠ i in U, (W i).Host (a.src i) (X i) := by
  filter_upwards [h.host,a.bundle_src,a.eta_src] with i hx hb hi
  exact ⟨hb, hi.symm ▸ hx⟩

theorem host_tgt (h : a.g.Cut X Y) : V.Host a.tgt Y :=
  h.eq ▸ a.host_cut X

variable {a} in
theorem Recover.congr (h : a.Recover X Y) (e : ∀ᶠ i in U, X i = X' i) :
    a.Recover X' Y :=
  ⟨h.cut.congr e, h.reg, (h.ev.and e).mono (fun _ ⟨hi,he⟩ => he ▸ hi),
   h.lim.congr' (e.mono fun _ he => congrArg _ he)⟩

variable [L.BundleLaws]

theorem d : Tendsto (fun i => (W i).d (a.src i)) U (𝓝 (V.d a.tgt)) :=
  BundleLaws.d a

theorem slope : Tendsto (fun i => (W i).slope (a.src i)) U (𝓝 (V.slope a.tgt)) :=
  BundleLaws.slope a

variable {a} {b : L.BLink}

theorem tgt_eq (hs : ∀ᶠ i in U, a.src i = b.src i) (hg : a.g = b.g) :
    a.tgt = b.tgt :=
  a.pass.eq_of (hg.symm ▸ b.pass) hs

theorem ext_g (hs : a.src = b.src) (hg : a.g = b.g) : a = b :=
  ext hs (tgt_eq (.of_forall fun i => congrFun hs i) hg) hg

def changeSrc (a : L.BLink) (e : ∀ᶠ i in U, a.src i = A i) : L.BLink :=
  ⟨_,_,_,a.pass.congr e⟩

theorem recover_of_adm (cut : a.g.Cut X Y) (reg : ∀ᶠ i in U, (W i).Reg (a.src i) (X i))
    (pre : Adm U W (fun i => (W i).pre (a.src i) (X i)))
    (post : Adm U W (fun i => (W i).post (a.src i) (X i))) : a.Recover X Y :=
  BundleLaws.recover_iff.mpr ⟨cut,reg,pre,post⟩

theorem Recover.adm_pre (h : a.Recover X Y) :
    Adm U W (fun i => (W i).pre (a.src i) (X i)) :=
  (BundleLaws.recover_iff.mp h).2.2.1

theorem Recover.adm_post (h : a.Recover X Y) :
    Adm U W (fun i => (W i).post (a.src i) (X i)) :=
  (BundleLaws.recover_iff.mp h).2.2.2

theorem FullCut.congr {F F' G} (h : a.FullCut F G) (e : ∀ᶠ i in U, F i = F' i) :
    a.FullCut F' G :=
  ⟨(h.host.and e).mono (fun _ ⟨hi,he⟩ => he ▸ hi), h.le, h.pass.congr (e.mono fun _ he =>
    congrArg _ he)⟩

end BLink
end

namespace TLink
variable [L.FractionLaws] [L.CutLaws]
variable {x y : L.TLink} {A A' : ∀ i, (W i).C.Cut} {B B' : V.C.Cut}

namespace Cut

theorem mono (h : x.Cut A B) (k : x.Cut A' B') (e : ∀ᶠ i in U, A i ≤ A' i) : B ≤ B' :=
  CutLaws.mono h k e

theorem eq_of (h : x.Cut A B) (k : x.Cut A' B') (e : ∀ᶠ i in U, A i = A' i) : B = B' :=
  le_antisymm (h.mono k (e.mono fun _ he => he.le)) (k.mono h (e.mono fun _ he => he.ge))

theorem unique (h : x.Cut A B) (k : x.Cut A B') : B = B' :=
  h.eq_of k (.of_forall fun _ => rfl)

theorem congr (h : x.Cut A B) (e : ∀ᶠ i in U, A i = A' i) : x.Cut A' B := by
  obtain ⟨B', k⟩ := CutLaws.total x (F := A') ((h.host.and e).mono fun _ ⟨hi,he⟩ => he ▸ hi)
  rwa [h.eq_of k e]

theorem charge (h : x.Cut A B) :
    Tendsto (fun i => (W i).charge (A i)) U (𝓝 (V.charge B)) :=
  CutLaws.charge h

theorem bot (x : L.TLink) : x.Cut (fun _ => ⊥) ⊥ :=
  CutLaws.bot x

theorem full (x : L.TLink) : x.Cut (fun i => (x.src i).full) x.tgt.full :=
  CutLaws.full x

theorem sup (h : x.Cut A B) (k : x.Cut A' B') :
    x.Cut (fun i => A i ⊔ A' i) (B ⊔ B') :=
  CutLaws.sup h k

theorem inf (h : x.Cut A B) (k : x.Cut A' B') :
    x.Cut (fun i => A i ⊓ A' i) (B ⊓ B') :=
  CutLaws.inf h k

theorem box (h : x.Cut A B) (k : y.Cut A' B') :
    (x.plus y).Cut (fun i => (x.src i).box (y.src i) (A i) (A' i)) (x.tgt.box y.tgt B B') :=
  CutLaws.box h k

theorem mul (h : x.Cut A B) (k : y.Cut A' B') :
    (x * y).Cut (fun i => A i * A' i) (B * B') :=
  CutLaws.mul h k

theorem mulLeft (h : x.Cut A B) (a : L.BLink) :
    (x.mulLeft a).Cut (fun i => (a.src i).full * A i) (a.tgt.full * B) :=
  CutLaws.mul_left a h

theorem mulRight (h : x.Cut A B) (a : L.BLink) :
    (x.mulRight a).Cut (fun i => A i * (a.src i).full) (B * a.tgt.full) :=
  CutLaws.mul_right a h

end Cut
variable (x)

theorem d : Tendsto (fun i => (W i).d (x.src i)) U (𝓝 (V.d x.tgt)) :=
  (Cut.full x).charge

theorem cut_restrict (A : ∀ i, (W i).C.Cut) :
    x.Cut (fun i => A i ⊓ (x.src i).full) (x.cut A) :=
  Classical.epsilon_spec (CutLaws.total x (.of_forall fun _ => inf_le_right))

theorem cut_le_full (A : ∀ i, (W i).C.Cut) : x.cut A ≤ x.tgt.full := (x.cut_restrict A).le

theorem cut_self (h : ∀ᶠ i in U, A i ≤ (x.src i).full) : x.Cut A (x.cut A) :=
  (x.cut_restrict A).congr (h.mono fun _ hi => inf_eq_left.mpr hi)

variable {x} in
theorem Cut.eq (h : x.Cut A B) : x.cut A = B := (x.cut_self h.host).unique h

theorem cut_mono (h : ∀ᶠ i in U, A i ≤ A' i) : x.cut A ≤ x.cut A' :=
  (x.cut_restrict A).mono (x.cut_restrict A') (h.mono fun _ hi => inf_le_inf hi le_rfl)

theorem cut_congr (h : ∀ᶠ i in U, A i = A' i) : x.cut A = x.cut A' :=
  (x.cut_restrict A).eq_of (x.cut_restrict A') (h.mono fun _ hi => by rw [hi])

@[simp] theorem cut_bot : x.cut (fun _ => ⊥) = ⊥ := (Cut.bot x).eq

@[simp] theorem cut_full : x.cut (fun i => (x.src i).full) = x.tgt.full := (Cut.full x).eq

theorem cut_inf (A A' : ∀ i, (W i).C.Cut) :
    x.cut (fun i => A i ⊓ A' i) = x.cut A ⊓ x.cut A' :=
  (x.cut_restrict _).eq_of ((x.cut_restrict A).inf (x.cut_restrict A'))
    (.of_forall fun _ => by rw [inf_inf_inf_comm, inf_idem])

theorem cut_sup (A A' : ∀ i, (W i).C.Cut) :
    x.cut (fun i => A i ⊔ A' i) = x.cut A ⊔ x.cut A' :=
  (x.cut_restrict _).eq_of ((x.cut_restrict A).sup (x.cut_restrict A'))
    (.of_forall fun _ => Sheet.Cut.sup_inf_full_distrib ..)

end TLink

namespace Lines
variable [L.FractionLaws] [L.PlaceLaws]
variable {v v' : ∀ i, (W i).Place} {w w' : V.Place} (p : L.Lines v w)
include p

theorem coprime (p' : L.Lines v' w') (h : ∀ᶠ i in U, (v i).Coprime (v' i)) :
    w.Coprime w' :=
  PlaceLaws.coprime p p' h

theorem red_surj {h : ℝ} (hh : 0 ≤ h) (a : L.BLink) {B}
    (le : B ≤ (w.red h a.tgt).full) : ∃ A, (p.red hh a).Cut A B :=
  PlaceLaws.red_surj p hh a le

theorem spec_reg {h : ℝ} (hh : 0 ≤ h) (a : L.BLink) {X Y} (hX : a.g.Cut X Y)
    (dom : ∀ᶠ i in U, (v i).Dom (a.src i) (X i)) (reg : V.Reg a.tgt Y) :
    (p.red hh a).Cut (fun i => (v i).spec h (a.src i) (X i)) (w.spec h a.tgt Y) :=
  PlaceLaws.spec_reg p hh a hX dom reg

end Lines

variable (L) [L.FractionLaws] [L.PlaceLaws]

theorem exists_lines (v : ∀ i, (W i).Place) (r : ℝ) (h : ∀ᶠ i in U, (v i).weight = r) :
    ∃ w, L.Lines v w :=
  PlaceLaws.exists_lines v r h

theorem exists_specializes (v : ∀ i, (W i).Place) (r : ℝ) (h : ∀ᶠ i in U, (v i).weight = r)
    (ext : ∀ᶠ i in U, (v i).Extended) : ∃ w, L.Specializes v w :=
  PlaceLaws.exists_specializes v r h ext

end OAI.NumberTheory.BSD.RADCOM.Coh.Ultra
