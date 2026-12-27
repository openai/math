module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.Aug
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat.Slat
public import Mathlib.CategoryTheory.SingleObj

/-!
Bar resolution diagram, integral, on a finite piece.

The slot index here is the simplex representative (tuple with head 1).
For a differential we remember the target slot AND arrow of the one-object
category; these are exactly base slot plus transition for every face.
Equivalently, marking by that pair lifts to the homogeneous resolution:
the row marked this way computes the tuple boundary. This gives d²=0
before any specialization.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

open BSD.Plate

namespace BSD.Plate.Word

variable {X Y : Type}

def slip : (X →₀ ℤ) →ₗ[ℤ] Word X :=
  Finsupp.linearCombination ℤ single

lemma slip_single (x : X) (z : ℤ) :
    slip (Finsupp.single x z) = z • single x :=
  Finsupp.linearCombination_single ..

lemma coeff_slip (p : X →₀ ℤ) (x : X) :
    (slip p).coeff x = p x := by
  classical
  induction p using Finsupp.induction_linear with
  | zero => simp
  | add => simp_all
  | single => simp [slip_single,coeff_single,Finsupp.single_apply,eq_comm]

lemma map_slip (p : X →₀ ℤ) (f : X → Y) :
    (slip p).map f = slip (p.mapDomain f) := by
  induction p using Finsupp.induction_linear with
  | zero => simp
  | add => simp_all [Finsupp.mapDomain_add]
  | single => simp [slip_single]


lemma run_slip (p : X →₀ ℤ) (f : X → ℤ) :
    (slip p).run f = Finsupp.linearCombination ℤ f p := by
  induction p using Finsupp.induction_linear <;> simp [slip_single, *]

lemma bind_slip (p : X →₀ ℤ) (f : X → (Y →₀ ℤ)) :
    (slip p).bind (slip <| f ·) = slip (Finsupp.linearCombination ℤ f p) := by
  induction p using Finsupp.induction_linear <;> simp [slip_single, *]

lemma coeff_map_inj (w : Word X) {f : X → Y} (hf : Function.Injective f) (x : X) :
    (w.map f).coeff (f x) = w.coeff x := by
  classical
  simp [coeff,hf.eq_iff]

end BSD.Plate.Word

namespace BSDSpec.RegImage.Slat

variable {G H : Type}

def edge (s : Slat G) : Word (Slat G) := Word.slip s.bord

section Edge

variable (s : Slat G)

theorem coeff_edge (t : Slat G) :
    s.edge.coeff t = s.bord t := Word.coeff_slip ..

theorem edge_faces : s.edge.All s.Touches :=
  Word.all_iff.mpr fun _ h => touches_bord (by rwa [← coeff_edge])

theorem edge_edge : s.edge.bind edge = 0 := by
  unfold edge
  rw [Word.bind_slip,bord_bord,map_zero]

theorem edge_aug : s.edge.run aug = 0 := by rw [edge,Word.run_slip,aug_bord]

theorem edge_map (f : G → H) :
    (s.map f).edge = s.edge.map (Slat.map f) := by
  rw [edge,bord_map,← Word.map_slip]
  rfl

theorem edge_tag [Group G] (g : G) :
    (s.tag g).edge = s.edge.map (tag g) := s.edge_map _

end Edge

theorem len_aug (s : Slat G) (h : s.aug ≠ 0) : s.len = 0 := by
  cases s; rfl; exact (h rfl).elim

namespace Bank

variable [Group G] (B : Bank G)

instance cells : Finite B.Cell := B.fin

theorem root_len (i : B.Cell) (h : i.val.len = 0) : i = B.root := by
  rcases i with ⟨s,p⟩
  cases s with
  | tip g =>
    cases (B.normal _ p : g = 1)
    rfl
  | add => cases h

abbrev obj (_ : B.Cell) := SingleObj.star G
def deg (s : B.Cell) : ℤ := s.val.len

def mark {y} (p : Σ t, y ⟶ B.obj t) : Slat G := p.1.val.tag p.2

theorem head_mark {y} (p : Σ t, y ⟶ B.obj t) : (B.mark p).head = (p.2 : G) := by
  rw [mark,head_tag,B.normal _ p.1.prop,one_mul]

theorem core_mark {y} (p : Σ t, y ⟶ B.obj t) : (B.mark p).core = p.1.val := by
  rw [mark,core_tag,core,B.normal _ p.1.prop,inv_one,tag_one]

theorem mark_inj {y} : Function.Injective (B.mark (y := y)) := by
  rintro ⟨t,f⟩ ⟨u,g⟩ h
  have h₁ := congrArg core h
  have h₂ := congrArg head h
  rw [core_mark,core_mark] at h₁
  rw [head_mark,head_mark] at h₂
  cases (Subtype.ext h₁ : t = u)
  cases (h₂ : f = g)
  rfl

def Wears (δ : DMat B.obj B.obj) :=
  ∀ s, (δ s).map B.mark = s.val.edge

theorem wears : ∃ δ, B.Wears δ ∧ δ.Deg B.deg B.deg 1 := by
  have row (s : B.Cell) :
      ∃ w : Word (Σ t, B.obj s ⟶ B.obj t),
        w.All (fun p => B.deg s = B.deg p.1 + 1) ∧ w.map B.mark = s.val.edge := by
    refine (edge_faces _).lift ?_
    rintro t f
    refine ⟨⟨⟨_,B.faces _ s.prop t f⟩,t.head⟩,?_,tag_core _⟩
    change (s.val.len : ℤ) = (t.core.len : ℤ) + 1
    rw [len_core,f.len]; simp
  choose w p q using row
  exact ⟨w,q,p⟩

variable {δ : DMat B.obj B.obj}

theorem worn (w : B.Wears δ) (s) (g : G) :
    (δ s).map (fun p => p.1.val.tag ((p.2 : G)*g)) = (s.val.tag g).edge := by
  rw [edge_tag,← w,Word.map_map]
  simp_rw [mark,tag_tag]

theorem square (w : B.Wears δ) : δ ≫ₘ δ = 0 := by
  funext s
  apply Word.map_injective B.mark_inj
  change (δ s).bind (fun p =>
    (δ p.1).map (fun q => q.1.val.tag ((q.2 : G)*(p.2 : G)))) = 0
  simp_rw [B.worn w]
  change ((δ s).map B.mark).bind edge = 0
  rw [w,edge_edge]

@[instance_reducible]
def dia : Dia (SingleObj G) where
  shape := .many B.Cell B.deg
  X := B.obj
  δ := B.wears.choose
  δ_deg := B.wears.choose_spec.2
  δδ := B.square B.wears.choose_spec.1

theorem worn_dia : B.Wears B.dia.δ := B.wears.choose_spec.1

def coda : B.dia.Coda 0 :=
  .ofVal (fun s => s.val.aug)
    (fun s h => congrArg (fun n : ℕ => (n : ℤ)) (s.val.len_aug h))
    (fun s => by
      have k := s.val.edge_aug
      rw [← B.worn_dia s,Word.run_map] at k
      simp_rw [mark,aug_tag] at k
      exact k)

theorem val_coda (s) : B.coda.val s = s.val.aug :=
  Dia.Coda.ofVal_val ..

theorem d_aug (i : B.Cell) :
    (B.dia.δ i).run (fun p => p.1.val.aug) = 0 := by
  have h := B.coda.closed_val i
  simp_rw [B.val_coda] at h
  exact h

theorem markδ (i : B.Cell) : (B.dia.δ i).map B.mark = i.val.edge := B.worn_dia _

theorem coeffδ (i : B.Cell) (p) :
    (B.dia.δ i).coeff p = i.val.bord (B.mark p) := by
  rw [← Word.coeff_map_inj _ B.mark_inj,markδ,coeff_edge]

theorem rowδ (i : B.Cell) :
    (B.dia.δ i).map (fun p => p.1.val) = Word.slip i.val.delta := by
  rw [delta,← Word.map_slip,← edge,← B.markδ i,Word.map_map]
  simp_rw [core_mark]

theorem coeff_rowδ (i j : B.Cell) :
    ((B.dia.δ i).map Sigma.fst).coeff j = i.val.delta j.val := by
  rw [← Word.coeff_map_inj _ Subtype.val_injective,Word.map_map,rowδ,Word.coeff_slip]

section

variable [Group H]

/-- Map of finite pieces along a change of group. -/
def Into (C : Bank H) (f : G →* H) :=
  ∀ i : B.Cell, i.val.map f ∈ C.set

namespace Into

variable {B} {C : Bank H} {f : G →* H} (h : B.Into C f)

def cell (i : B.Cell) : C.Cell := ⟨_, h i⟩

def move : B.dia.map f.toFunctor ⟶ᵈ C.dia :=
  .quick₀ (fun i => Word.single ⟨h.cell i, 1⟩) (fun i => Word.All.single (by
    change (i.val.len : ℤ) = (i.val.map f).len + 0
    rw [len_map,add_zero])) (by
    funext i
    apply Word.map_injective C.mark_inj
    change (B.dia.δ i).map (fun p => (p.1.val.map f).tag (1 * f p.2)) =
      (C.dia.δ (h.cell i)).map (fun p => p.1.val.tag ((p.2:H) * 1))
    erw [C.worn C.worn_dia (h.cell i) 1,tag_one]
    change _ = (i.val.map f).edge
    rw [edge_map,← B.markδ,Word.map_map]
    simp_rw [one_mul,mark,map_tag])

theorem fetch : C.coda.fetch h.move = B.coda.tag f.toFunctor := by
  apply Dia.Coda.ext
  intro i
  change C.coda.val (h.cell i) = B.coda.val i
  rw [val_coda,val_coda]
  exact aug_map ..

theorem word {k} (z : B.dia.Intro k) :
    ((z.tag f.toFunctor).push h.move).word = z.word.map h.cell :=
  rfl

end Into
end

theorem into_id (C : Bank G) (h : B.set ⊆ C.set) :
    B.Into C (MonoidHom.id G) := by
  intro i
  change i.val.map id ∈ C.set
  rw [map_id]
  exact h i.prop

end Bank
end BSDSpec.RegImage.Slat

end OAI.NumberTheory.BirchSwinnertonDyer
