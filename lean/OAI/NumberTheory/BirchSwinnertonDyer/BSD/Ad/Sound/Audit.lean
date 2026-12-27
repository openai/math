module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Sound.Pack

/-!
# Bills across labels

An audit is an internal scalar matrix from labels to labels. Its bill is
amplification-invariant, covariant, submatrix-monotone.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Sound
open _root_.Filter Filter H.Row Mat
open scoped Topology

open Cloud H2
open scoped Classical

variable {e : Env} {A B P Q : Slot} [Live A] [Live B]
variable [Live P] [Live Q]
variable {ι : Type} [Fintype ι] [Nonempty ι]

/-- Cell amplification, allowing arbitrary spectator. -/
def pad (X : Cell e A P) (z : Cloud e B) : Cell e (A*B) P :=
  perm (.assoc _ _ _) (X.ten z)

variable {X : Cell e A P} {Y : Cell e A Q}


section
variable (z : Cloud e B)

@[simp] theorem pad_batch (x : Cloud e A) :
    pad (batch P x) z = batch P (x.ten z) :=
  ten_assoc ..

omit [Live P] [Live Q] [Live A] [Live B] in
private theorem pad_comm (f : Op Q P) :
    (BasisChange.perm (.assoc Q A B)).mat ◆ ((air f) ⍟ 1) =
      air f ◆ (BasisChange.perm (.assoc P A B)).mat := by
  simpa [air] using Reindex.assoc_nat f (1 : Op A A) (1 : Op B B)

theorem Send.padded {f} (h : Send X f Y) : Send (pad X z) f (pad Y z) :=
  ((Matches.perm _ _).carry (Matches.perm _ _) (pad_comm f)).mpr (h.carry.kron .one)

variable [Span e P] [Span e Q]

theorem bill_pad {f} (hf : e.Tame f) :
    bill (pad X z) (air f) (pad Y z) = bill X (air f) Y :=
  congrArg (width e Q * ·)
    (((Matches.perm _ _).leak (Matches.perm _ _) ((admits hf).kron .one)
      (pad_comm f)).trans (leak_ten (admits hf) ..))

theorem pad_pack (x : ι → Cloud e A) :
    pad (pack P x) z = pack P (fun i => (x i).ten z) := by
  apply Packed.eq
  constructor
  · intro i; rw [← pad_batch]; exact (packed.has i).padded _
  · intro i; rw [← pad_batch]; exact (packed.gives i).padded _

end


def tune (g : BasisChange B A) (X : Cell e A P) : Cell e B P :=
  act ((BasisChange.refl P).kron g) X

section
variable {g : BasisChange B A} (hg : e.Ready g)

omit [Live P] [Live Q] [Live A] [Live B] in
private theorem tune_comm (f : Op Q P) :
    ((BasisChange.refl Q).kron g).mat ◆ air f =
      air f ◆ ((BasisChange.refl P).kron g).mat := by
  simp [air,kron_mm]

include hg

theorem tune_batch (x : Cloud e A) : tune g (batch P x) = batch P (act g x) := by
  unfold tune batch
  rw [act_kron .refl hg,act_refl]

theorem Send.tuned {f} (h : Send X f Y) : Send (tune g X) f (tune g Y) :=
  ((Matches.act (.kron .refl hg) X).carry (Matches.act (.kron .refl hg) Y)
    (tune_comm f)).mpr h

variable [Span e P] [Span e Q]

theorem bill_tune {f} (hf : e.Tame f) :
    bill (tune g X) (air f) (tune g Y) = bill X (air f) Y :=
  congrArg (width e Q * ·)
    ((Matches.act (.kron .refl hg) X).leak (Matches.act (.kron .refl hg) Y)
      (admits hf) (tune_comm f))

theorem tune_pack (x : ι → Cloud e A) :
    tune g (pack P x) = pack P (fun i => act g (x i)) := by
  apply Packed.eq
  constructor
  · intro i; rw [← tune_batch hg]; exact (packed.has i).tuned hg
  · intro i; rw [← tune_batch hg]; exact (packed.gives i).tuned hg

end


/-- An audit. -/
abbrev Test (ι : Type) [Fintype ι] (P Q : Slot) := Op (tag ι * Q) (tag ι * P)

variable [Span e P] [Span e Q]

/-- Price of an audit. -/
def audit (f : Test ι P Q) (x y : ι → Cloud e A) :=
  bill (pack P x) (air f) (pack Q y)

variable {x y : ι → Cloud e A} {f : Test ι P Q}

section

variable (hf : e.Tame f)
include hf

theorem audit_ten (z : Cloud e B) :
    audit f (fun i => (x i).ten z) (fun i => (y i).ten z) = audit f x y := by
  rw [audit,← pad_pack, ← pad_pack,bill_pad _ hf,audit]

theorem audit_act {g : BasisChange B A} (hg : e.Ready g) :
    audit f (fun i => act g (x i)) (fun i => act g (y i)) = audit f x y := by
  rw [audit,← tune_pack hg, ← tune_pack hg,bill_tune hg hf,audit]

theorem audit_nonneg : 0 ≤ audit f x y := bill_nonneg (admits hf)

theorem audit_shift (s) :
    audit f (fun i => shift s (x i)) (fun i => shift s (y i)) = audit f x y := by
  rw [audit,audit,bill,bill,pack_shift,pack_shift,leak_shift (admits hf)]

theorem audit_same {g} (h : Send (pack P x) (g-f) (pack Q y)) :
    audit g x y = audit f x y :=
  bill_same hf h

theorem audit_alike {g : Test ι P Q} (h : ∀ᶠ n in e.u, g n = f n) :
    audit g x y = audit f x y :=
  bill_alike hf h


theorem tendsto_audit {T : Type*} {l : Filter T} {u v : T → ι → Cloud e A}
    (hx : ∀ i, Tendsto (fun t => u t i) l (𝓝 (x i)))
    (hy : ∀ i, Tendsto (fun t => v t i) l (𝓝 (y i))) :
    Tendsto (fun t => audit f (u t) (v t)) l (𝓝 (audit f x y)) :=
  tendsto_bill (admits hf) (tendsto_pack hx) (tendsto_pack hy)

end

section
variable (hf : e.Cost f 0) (o : Cloud e A)
include hf

theorem audit_const : audit f (fun _ => o) (fun _ => o) = 0 := by
  rw [audit,pack_const,pack_const]
  exact bill_free (Send.batchFree hf o).carry

theorem audit_inf :
    audit f (fun i => x i ⊓ o) (fun i => y i ⊓ o) ≤ audit f x y := by
  rw [audit,pack_inf,pack_inf,pack_const,pack_const]
  exact bill_inf (Send.batchFree hf o).carry

theorem audit_sup :
    audit f (fun i => x i ⊔ o) (fun i => y i ⊔ o) ≤ audit f x y := by
  rw [audit,pack_sup,pack_sup,pack_const,pack_const]
  exact bill_sup (Send.batchFree hf o).carry

end

/-! ### Local subtests -/

variable {κ : Type} [Fintype κ] [Nonempty κ] {P' Q' : Slot}
  [Live P'] [Span e P'] [Live Q'] [Span e Q']

section
variable (u v : κ → ι)

/-- Probe an audit, addressing each label to another and using scalar mixers
within labels. -/
def probe (a : κ → Op P P') (b : κ → Op Q' Q) (f : Test ι P Q) : Test κ P' Q' :=
  stack (fun j => b j ◆ take (v j)) ◆ f ◆ panel (fun i => plant (u i) ◆ a i)


variable {a : κ → Op P P'} {b : κ → Op Q' Q}

omit [Live P] [Live Q] [Live P'] [Live Q'] [Nonempty ι] [Nonempty κ] in
theorem probe_corner (i j : κ) :
    take j ◆ probe u v a b f ◆ plant i =
      b j ◆ take (v j) ◆ f ◆ plant (u i) ◆ a i := by
  unfold probe
  rw [mm_assoc,mm_assoc,panel_mm_plant, ← mm_assoc,take_stack,mm_assoc]

omit [Live P] [Live Q] [Live P'] [Live Q'] [Nonempty ι] [Nonempty κ] in
theorem probe_entry (n) (i j : κ) (k l) :
    probe u v a b f n (j,k) (i,l) =
      ∑ r, b j n k r * (∑ s, f n (v j,r) (u i,s) * a i n s l) := by
  have h := probe_corner (f:=f) (a:=a) (b:=b) u v i j
  rw [← mm_assoc f, ← mm_assoc (take (v j))] at h
  calc
    _ = (take j ◆ probe u v a b f ◆ plant i) n k l := by rw [take_entry,plant_entry]
    _ = _ := by
      rw [h,mm_apply,Matrix.mul_apply,mm_apply]
      apply Finset.sum_congr rfl
      intro r _
      rw [Matrix.mul_apply]
      congr 1
      exact Finset.sum_congr rfl fun _ _ => by rw [take_entry,plant_entry]

theorem tame_probe (ha : ∀ i, e.Tame (a i)) (hb : ∀ i, e.Tame (b i)) (hf : e.Tame f) :
    e.Tame (probe u v a b f) :=
  (tame_stack (fun j => (hb j).mm (cost_take _).tame)).mm
    (hf.mm (tame_panel (fun i => (cost_plant _).tame.mm (ha i))))


theorem cost_probe (ha : ∀ i, e.Cost (a i) 0) (hb : ∀ i, e.Cost (b i) 0)
    (hf : e.Cost f 0) :
    e.Cost (probe u v a b f) 0 := by
  simpa [probe] using
    (cost_stack (fun j => (hb j).mm (cost_take (v j)))).mm
      (hf.mm (cost_panel (fun i => (cost_plant (u i)).mm (ha i))))

theorem audit_probe (ha : ∀ i, e.Cost (a i) 0) (hb : ∀ i, e.Cost (b i) 0)
    (hf : e.Tame f) :
    audit (probe u v a b f) (x ∘ u) (y ∘ v) ≤ audit f x y := by
  unfold audit probe
  refine (bill_after (hf.mm (tame_panel (fun i => (cost_plant _).tame.mm (ha i).tame)))
    (Y:=pack _ y) ((send_stack_pack _).mpr (fun j => ?_))).trans
      (bill_before hf ((send_panel_pack _).mpr (fun i => ?_)))
  · exact (packed.gives (v j)).mixFree (hb j)
  · exact (Send.batchFree (ha i) _).mm (packed.has (u i))

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Sound
