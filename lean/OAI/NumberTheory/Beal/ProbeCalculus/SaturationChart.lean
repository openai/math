module
public import OAI.NumberTheory.Beal.ProbeCalculus.SaturationSamples
public import OAI.NumberTheory.Beal.ProbeCalculus.RawProbes

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Beal.ProbeCalculus.Internal
open OAI.NumberTheory.Beal.Cone Filter
open scoped Classical
set_option autoImplicit false

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)}
variable {C : ι → Type} [∀ i, Finite (C i)] [∀ i, Nonempty (C i)]
variable {I J K : Sector}

namespace Saturation

/-- Tag of a witness request: a raw probe. -/
structure Tag (L : Series u) where
  X : ι → Type
  [fin : ∀ i, Finite (X i)]
  [grp : ∀ i, AddCommGroup (X i)]
  probe : Raw L X

attribute [instance] Tag.fin Tag.grp

abbrev Args (L : Series u) : Tag L → ι → Type := Tag.X

end Saturation

abbrev Samples (L : Series u) := Saturation.Sample (Saturation.Args L)

namespace Saturation

/-- Chart: context plus projection of the samples. -/
structure Chart (L : Series u) where
  C : ι → Type
  [fin : ∀ i, Finite (C i)]
  [ne : ∀ i, Nonempty (C i)]
  ctx : Ctx L C
  proj : Projection (Args L) C

attribute [instance] Chart.fin Chart.ne

def Chart.root (Γ : Ctx L C) : Chart L where
  C := C
  ctx := Γ
  proj := Projection.root C

structure Edge (c : Chart L) where
  tag : Tag L
  x : ∀ i, c.C i → tag.X i
  supplies : c.ctx.Supplies tag.probe x
  addr : Address (Args L)
  fresh : addr ∉ c.proj.supp
  request : addr.request = some ⟨tag, fun i ω => x i (c.proj.map i ω)⟩

variable {c d e : Chart L}

theorem Edge.addr_injective : Function.Injective (Edge.addr (c := c)) := by
  rintro ⟨t,x,_,a,_,hx⟩ ⟨t',x',_,a',_,hx'⟩ h
  obtain rfl : a = a' := h
  obtain rfl : t = t' := congrArg Sigma.fst (Option.some.inj (hx.symm.trans hx'))
  have hmap := eq_of_heq (Sigma.mk.inj (Option.some.inj (hx.symm.trans hx'))).2
  obtain rfl : x = x' := by
    funext i b
    obtain ⟨ω,rfl⟩ := c.proj.surj i b
    exact congrFun (congrFun hmap i) ω
  rfl

def Edge.target (f : Edge c) : Chart L where
  C i := c.C i × f.tag.probe.Y i
  ctx := c.ctx.att f.tag.probe f.x
  proj := c.proj.fresh f.tag.probe.Y f.addr f.fresh

structure Iso (c d : Chart L) where
  e : ∀ i, d.C i ≃ c.C i
  ctx : c.ctx.Iso d.ctx e
  map : ∀ i ω, e i (d.proj.map i ω) = c.proj.map i ω
  supp : c.proj.supp = d.proj.supp

inductive Step (c : Chart L) : Chart L → Prop where
  | iso {d : Chart L} : Iso c d → Step c d
  | edge (f : Edge c) : Step c f.target

instance : Preorder (Chart L) where
  le := Relation.ReflTransGen Step
  le_refl _ := .refl
  le_trans _ _ _ := Relation.ReflTransGen.trans

theorem Step.le (h : Step c d) : c ≤ d :=
  Relation.ReflTransGen.single h

/-- Attach a supplied probe using a fresh address in the sample space. -/
theorem exists_att [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
    (P : Raw L X) (x : ∀ i, c.C i → X i)
    (h : c.ctx.Supplies P x) :
    ∃ p : Projection (Args L) (fun i => c.C i × P.Y i),
      c ≤ (⟨_, c.ctx.att P x, p⟩ : Chart L) ∧
      ∀ i ω, (p.map i ω).1 = c.proj.map i ω := by
  let t : Tag L := ⟨_, P⟩
  obtain ⟨a,ha,hr⟩ := c.proj.exists_address t x
  exact ⟨_, (Step.edge ⟨t,x,h,a,ha,hr⟩).le, fun _ _ => rfl⟩

end Saturation
end OAI.NumberTheory.Beal.ProbeCalculus.Internal
