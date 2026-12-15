module
public import OAI.NumberTheory.Beal.ProbeCalculus.ReadBounds

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Beal.ProbeCalculus.Internal
open OAI.NumberTheory.Beal.Cone Filter
set_option autoImplicit false

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)} {C : ∀ i, Env (Z i)}
variable {I J K : Sector} {a b c : Plane} {s t : ι → Plane}
variable {D : ι → Type} [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
variable {H : ι → Type} [∀ i, Finite (H i)] [∀ i, Nonempty (H i)]
variable {Γ : Ctx L D} {Δ : Ctx L H}

theorem Ctx.Assigns.map [Costs] {x : ∀ i, D i → X i} (hx : Γ.Assigns A x)
    {f : ∀ i, X i → Y i} (hf : ∀ᶠ i in u, (A i).Local (B i) (f i)) :
    Γ.Assigns B (fun i z => f i (x i z)) := by
  refine ⟨?_, hx.2.map f⟩
  filter_upwards [hx.1,hf] with i hi ki using ki.comp hi

theorem Ctx.Assigns.typed {x : ∀ i, D i → X i} (hx : Γ.Assigns A x)
    {f : ∀ i, X i → Y i} (hf : ∀ᶠ i in u, (A i).Typed I (f i)) :
    Γ.Typed I (fun i z => f i (x i z)) := by
  filter_upwards [hx.1,hf] with i hi ki using ki.comp hi

abbrev ProbeRequest.comap (p : ProbeRequest L X) (f : ∀ i, Y i → X i) : ProbeRequest L Y :=
  ⟨_, p.P, fun i y => p.f i (f i y)⟩

variable [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
variable {R S T R' S' : Read L A} {d e : Asymptotic u}
variable {x : ∀ i, D i → X i}

variable [∀ i, Finite (Y i)] [∀ i, Nonempty (Y i)]

@[no_expose] def Read.comap (R : Read L A) (f : ∀ i, Y i → X i) : Read L B :=
  mk B (R.rep.comap f)

variable [Costs]

namespace World

variable {x : W.Val X}

theorem sees_comap
    {f : ∀ i, X i → Y i} (hf : ∀ᶠ i in u, (A i).Local (B i) (f i))
    {T : Read L B} :
    W.Sees (T.comap f : Read L A) x ↔
      W.Assigns A x ∧ W.Sees T (fun i w => f i (x i w)) := by
  rw [Read.comap, sees_mk]
  refine and_congr_right fun hx => ?_
  conv_rhs => rw [← Read.mk_rep T]
  rw [sees_mk, and_iff_right (hx.map hf)]

end World

theorem Ctx.eval_comap (hx : Γ.Assigns A x)
    (S : Read L B) (f : ∀ i, X i → Y i) :
    Γ.eval (S.comap f : Read L A) x = Γ.eval S (fun i z => f i (x i z)) :=
  eval_mk hx (S.rep.comap f)

namespace Read
open World

theorem comap_id (R : Read L A) : R.comap (fun _ => id) = R := by
  refine ext fun W x hx => ?_
  rw [sees_comap (Eventually.of_forall fun _ => Env.local_id), and_iff_right hx]
  rfl

section

variable {f : ∀ i, Y i → X i}
    (hf : ∀ᶠ i in u, (B i).Local (A i) (f i))
include hf

theorem comap_mk (p : ProbeRequest L X) :
    ((mk A p).comap f : Read L B) = mk B (p.comap f) := by
  refine ext fun W x hx => ?_
  simp only [sees_comap hf, sees_mk, hx, hx.map hf, true_and]

theorem comap_bot : ((⊥ : Read L A).comap f : Read L B) = ⊥ := by
  refine ext fun W x hx => ?_
  simp [sees_comap hf, hx, hx.map hf]

theorem comap_sup (R S : Read L A) :
    ((R ⊔ S).comap f : Read L B) = R.comap f ⊔ S.comap f := by
  refine ext fun W x hx => ?_
  simp [sees_comap hf, hx]

theorem comap_finset_sup {κ : Type*} (d : Finset κ) (R : κ → Read L A) :
    ((d.sup R).comap f : Read L B) = d.sup (fun j => (R j).comap f) := by
  refine ext fun W x hx => ?_
  simp [sees_comap hf, sees_finset_sup, hx, hx.map hf]

theorem comap_comap [∀ i, Finite (Z i)] [∀ i, Nonempty (Z i)]
    {g : ∀ i, Z i → Y i} (hg : ∀ᶠ i in u, (C i).Local (B i) (g i))
    (R : Read L A) :
    ((R.comap f : Read L B).comap g : Read L C) = R.comap (fun i z => f i (g i z)) := by
  have h : ∀ᶠ i in u, (C i).Local (A i) (fun z => f i (g i z)) := by
    filter_upwards [hf,hg] with i hi ki using hi.comp ki
  refine ext fun W x hx => ?_
  simp [sees_comap hg, sees_comap hf, sees_comap h, hx, hx.map hg]

theorem comap_mono (h : R ≤ S) : (R.comap f : Read L B) ≤ S.comap f := by
  rw [le_iff]
  intro W x
  rw [sees_comap hf, sees_comap hf]
  exact fun hx => ⟨hx.1, hx.2.mono h⟩

theorem comap_congr {g : ∀ i, Y i → X i} (h : ∀ᶠ i in u, f i = g i)
    (R : Read L A) :
    (R.comap f : Read L B) = R.comap g := by
  have hg : ∀ᶠ i in u, (B i).Local (A i) (g i) := by
    filter_upwards [hf,h] with i hi ki using ki ▸ hi
  refine ext fun W x hx => ?_
  simp only [sees_comap hf, sees_comap hg, hx, true_and]
  constructor <;> exact fun k => k.congr (h.mono fun _ hi => by rw [hi])

theorem UB.comap (h : R.UB S d) :
    (R.comap f : Read L B).UB (S.comap f) d := by
  intro D _ _ Γ x hx
  rw [Ctx.eval_comap hx, Ctx.eval_comap hx]
  exact h (hx.map hf)

end

theorem cost_comap {f : ∀ i, Y i ≃ X i}
    (hf : ∀ᶠ i in u, (B i).IsIso (A i) (f i))
    (R : Read L A) :
    (R.comap (fun i => f i) : Read L B).cost = R.cost := by
  have he : (Ctx.base L A).Iso (Ctx.base L B) f := by
    refine ⟨hf, Eventually.of_forall fun i => ?_⟩
    rw [Ctx.base_b, Ctx.base_b, Body.comap_tap]
    apply le_antisymm <;> apply Body.tap_mono
    · exact fun _ _ h => (f i).injective h
    · exact fun _ _ h => congrArg (f i) h
  rw [cost, cost, Ctx.eval_comap (Ctx.assigns_base ..)]
  exact he.eval R (fun _ => id)

end Read

end OAI.NumberTheory.Beal.ProbeCalculus.Internal
