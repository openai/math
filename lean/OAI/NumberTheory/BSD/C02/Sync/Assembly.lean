module
public import OAI.NumberTheory.BSD.C02.Sync.Balance
public import OAI.NumberTheory.BSD.C02.Sync.Meet
public import OAI.NumberTheory.BSD.C02.Sync.Render

/-!
# Generic synchronization assembly

Ready plates (agreement against tests, and fee bounds on quotes)
give a strong set. A maximal book extending it then has the common
geometry we want for our global system.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02.Sync
open HeckeWeil.AR HeckeWeil.G Emp

variable {P : Type} {ν : P → ℝ} {M : Mesh ν} {v₀ : P}
  {F : Frame} [Copies F] {D : Persona M F} {A B : F}

lemma testable {b : Bare ν} {A : b.F} {x : b.X A} (h : b.Testable x) :
    ∃ m : Test A, m.eval b.X = x := by
  induction h with
  | anchor _ t => exact ⟨.anchor _ t, by simp⟩
  | act g _ ih =>
    obtain ⟨m,rfl⟩ := ih
    exact ⟨.act g m, by simp⟩
  | ten _ _ ih j =>
    obtain ⟨m,rfl⟩ := ih
    obtain ⟨n,rfl⟩ := j
    exact ⟨.ten m n, by simp⟩
  | stack I _ ih =>
    choose m hm using ih
    exact ⟨.stack I m, by simp [hm]⟩
  | mix I g _ ih =>
    obtain ⟨m,rfl⟩ := ih
    exact ⟨.mix I g m, by simp⟩

variable [Fintype P]

namespace Shots

variable (S : Shots D v₀)

abbrev album := prod (fun i => (S.Y i).sky)

def frame (x : D.Family A) : S.album A :=
  put (fun i => (S.plate i).render x)

lemma frame_test (m : Test A) : S.frame (D.ray m) = m.eval S.album :=
  Emp.ext fun i => by rw [pr_eval]; exact Plate.render_test _ m

/-- Quoted points in the product of all skies. -/
def start : SetsOf S.album := fun A =>
  {z | ∃ (x : D.Family A) (a : ℝ), D.Quote x a ∧ S.frame x = z}

section
variable (h : D.Valid) {x : D.Family A} {a : ℝ}
include h

lemma frame_ten (hx : D.Quote x a) {y : D.Family B} {b} (hy : D.Quote y b) :
    S.frame (fun ω => x ω ⊗ᵍ y ω) = S.frame x ⊗ᵍ S.frame y :=
  Emp.ext fun i => (S.plate i).render_ten h hx hy

lemma attuned_frame (r : S.Ready) (hx : D.Quote x a) : Attuned (S.frame x) where
  tight := (tight_iff _).mpr (fun i => (S.plate i).render_tight h hx)
  agrees m i j := by
    obtain ⟨_,e,-⟩ := r hx m
    exact (e i).trans (e j).symm

lemma strong (r : S.Ready) : Strong S.start where
  attuned := by rintro _ _ ⟨_,_,hx,rfl⟩; exact S.attuned_frame h r hx
  test m := ⟨_,_,h.test m,S.frame_test m⟩
  tensor := by
    rintro _ _ _ _ ⟨_,_,hx,rfl⟩ ⟨_,_,hy,rfl⟩
    exact ⟨_,_,h.ten hx hy,S.frame_ten h hx hy⟩
  dilation := by
    rintro _ _ ⟨_,_,hx,rfl⟩ t
    rcases le_or_gt t 0 with ht|ht
    · rw [dil_nonpos ht]
      exact ⟨_,_,h.test (.anchor _ 0), by simp [frame_test]⟩
    exact ⟨_,_,h.dilation hx ht, Emp.ext fun i => (S.plate i).render_dil h hx ht.le⟩
  centered := by
    rintro _ _ ⟨_,_,hx,rfl⟩
    refine center_of_all _ fun i => ?_
    rw [dev, pr_shift, ← (S.attuned_frame h r hx).longitude i]
    exact (S.plate i).render_center h hx

end

/-- Choose a maximal book extending the seed. -/
structure Binding where
  pages : SetsOf S.album
  contains : S.start ≤ pages
  maximal : Maximal Book pages

lemma has_binding (h : D.Valid) (r : S.Ready) : Nonempty S.Binding := by
  obtain ⟨_,l,m⟩ := (S.strong h r).exists_max_book
  exact ⟨⟨_,l,m⟩⟩

namespace Binding

variable {S} (b : S.Binding)

instance : Subweb b.pages := ⟨b.maximal.1.gate, b.maximal.1.tensor⟩

instance : Region.Pointed (b.pages A) := ⟨b.maximal.1.zero _⟩

instance : Region.Lat (b.pages A) :=
  ⟨Book.inf_mem b.maximal, Book.sup_mem b.maximal⟩

instance : Region.ShiftClosed (b.pages A) := ⟨Book.shift_mem b.maximal⟩

instance : Region.DilClosed (b.pages A) := ⟨b.maximal.1.dilation⟩

instance : Region.Geo (b.pages A) :=
  ⟨Book.closed b.maximal _, Book.geoconvex b.maximal _⟩

instance : Region.NoTail (b.pages A) := ⟨fun hx => (b.maximal.1.attuned hx).tight⟩

instance : Subweb.ArrayClosed b.pages where
  stack_mem I _ _ := b.maximal.1.array I
  mix_mem I _ g := b.maximal.1.mixing I g

/-- Generic web. -/
abbrev web := S.album.sub b.pages

instance : TrivialCenter (S.album.sub b.pages) where
  center x hx := Book.center b.maximal x.mem none hx

def dir (i : Option P) : Emb b.web (S.Y i).sky where
  map x := pr i x.val
  zero _ := rfl
  dist x y := Book.dist_pr b.maximal x.mem y.mem i
  ten _ _ := rfl
  act _ _ := rfl

lemma dir_law (i) : (b.dir i).Law := ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

def beam : Beam b.web (fun v => S.Y (some v)) where
  R v x := b.dir (some v) x 1
  solar v :=
    { size := fun x => (Tits.isSolar_evalOne.size _).trans ((b.dir (some v)).size_map x)
      dist_le := fun x y =>
        (Tits.isSolar_evalOne.dist_le _ _).trans_eq ((b.dir (some v)).dist x y)
      shift := fun x t => Tits.axialSolar_evalOne.shift (b.dir (some v) x) t }
  R_act _ _ _ := rfl
  R_ten _ _ _ := rfl
  R_stack _ _ _ := rfl
  R_mix _ _ _ _ := rfl

lemma dir_apply (v) (x : b.web A) (t) :
    b.dir (some v) x t = b.beam.R v (dil t x) :=
  (Tits.evalOne_dil (b.dir (some v) x) t).symm

lemma val_eval (m : Test A) : (m.eval b.web).val = m.eval S.album := by
  induction m <;> simp [*]

lemma dir_eval (m : Test A) (i) :
    b.dir i (m.eval b.web) = m.eval (S.Y i).sky := by
  change pr i (m.eval b.web).val = _
  rw [val_eval, pr_eval]

lemma beam_eval (m : Test A) (v) :
    b.beam.R v (m.eval b.web) = m.eval (S.Y (some v)) := by
  change b.dir (some v) (m.eval b.web) 1 = _
  rw [dir_eval, Test.sky_apply_one]

abbrev bare : Bare ν := b.beam.bare M.pos

def name (x : D.Family A) : b.web A :=
  open Classical in if h : S.frame x ∈ b.pages A then ⟨_,h⟩ else 0

def quotes : Quotes b.bare :=
  fun y a => ∃ x, D.Quote x a ∧ S.frame x = y.val

variable {x : D.Family A} {a : ℝ}

lemma name_val (hx : D.Quote x a) : (b.name x).val = S.frame x := by
  rw [name, dite_eq_left (b.contains _ (show S.frame x ∈ S.start A from ⟨_,_,hx,rfl⟩))]

lemma honor (hx : D.Quote x a) : b.quotes (b.name x) a :=
  ⟨x, hx, (b.name_val hx).symm⟩

lemma realizes (h : D.Valid) (hx : D.Quote x a) (i t) :
    (S.plate i).Lim ((S.view i).along x t) (b.dir i (b.name x) t) := by
  change (S.plate i).Lim _ ((pr i (b.name x).val) t)
  rw [name_val _ hx]
  exact (S.plate i).lim_render h hx t

lemma quotes_test (h : D.Valid) (m : Test A) : b.quotes (m.eval b.web) 0 :=
  ⟨_, h.test m, (S.frame_test m).trans (b.val_eval m).symm⟩

lemma charge_dir (v) (x : b.web A) :
    charge (b.beam.R v) x = rayPair (b.dir (some v) x) := by
  unfold charge
  exact congrArg _ (funext fun t => (b.dir_apply v x t).symm)

lemma fee_test (r : S.Ready) {y : b.web A} (hy : b.quotes y a) (m : Test A) :
    b.bare.fee Finset.univ y (m.eval b.web) (fun v => b.beam.R v (m.eval b.web)) ≤ a := by
  obtain ⟨x,hx,e⟩ := hy
  have d (i) : b.dir i y = (S.plate i).render x :=
    congrArg (pr i) e.symm
  obtain ⟨c,hc,g⟩ := r hx m
  have p : pair y (m.eval b.web) = c := by
    rw [← (b.dir none).pair_map, d, dir_eval]
    exact hc none
  change ∑ v, ν v * (charge (b.beam.R v) y (b.beam.R v (m.eval b.web)) - pair y (m.eval b.web)) ≤ a
  simpa only [charge_dir, beam_eval, d, p]

set_option backward.isDefEq.respectTransparency false in
lemma feasible (h : D.Valid) (r : S.Ready) : Feasible b.bare.tests b.quotes where
  zero A := by simpa using b.quotes_test h (.anchor A 0)
  ticks A I f := by simpa using b.quotes_test h (.stack I (fun i => .anchor A (f i)))
  ten := by
    rintro _ _ _ _ _ _ ⟨_,hx,e⟩ ⟨_,hy,d⟩
    exact ⟨_, h.ten hx hy, (S.frame_ten h hx hy).trans (congrArg₂ _ e d)⟩
  fee_le := by
    intro _ x _ hx s hs _ _ hm
    refine (b.bare.tests.fee_mono hm x hs (Finset.subset_univ s)).trans ?_
    obtain ⟨ht,rfl⟩ := hm
    obtain ⟨m,rfl⟩ := testable ht
    exact b.fee_test r hx m

/-- Assemble the result. Windows are handled separately. -/
@[implicit_reducible] def result (h : D.Valid) (r : S.Ready) : Result D where
  X := b.web
  Y v := S.Y (some v)
  beam := b.beam
  dir v := b.dir (some v)
  dir_law v := b.dir_law (some v)
  dir_apply := b.dir_apply
  view v := S.view (some v)
  plate v := S.plate (some v)
  name := b.name
  quotes := b.quotes
  feasible := b.feasible h r
  honor := b.honor
  realizes v _ _ hx := b.realizes h hx (some v)

lemma unpad {x} (hx : x ⊗ᵍ 0 ∈ b.pages (A ▣ B)) : x ∈ b.pages A :=
  Book.unpad b.maximal hx

end Binding
end Shots

end OAI.NumberTheory.BSD.C02.Sync
