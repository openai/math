module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Bar.RaiseCell.Rise
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Lease.ArcWind
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Bar.RaiseCell.Start
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.ConeOps
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Twist
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Ground
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Structure
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.EvCells

/-!
Suspending all faces, with the commuting projectors.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Bar.RaiseCell
open CategoryTheory
open Dia
open Function Lease Arc

variable {k : Type} [Field k]

section Reach

variable {D E L : Dia (QP k)}

/-- The simultaneous anti-reset subspace. -/
def anti (D : Dia (QP k)) (s : List (D ⟶ᵈ D)) (b : k →+* ℂ) : Set (H D b) :=
  {x | ∀ f ∈ s, f.ev (beth b) x = 0}

/-- Identify one such subspace with another. -/
def Reach (D : Dia (QP k)) (s : List (D ⟶ᵈ D))
    (E : Dia (QP k)) (t : List (E ⟶ᵈ E)) (d m : ℤ) : Prop :=
  ∀ b : k →+* Qbar, ∃ f : (H D (arch b)).Hom (H E (arch b)) d,
    (real D b).Hom ((real E b).twist m) f.overQ (seat b) ∧
      Set.BijOn f (anti D s (arch b)) (anti E t (arch b))

variable {s : List (D ⟶ᵈ D)} {t : List (E ⟶ᵈ E)} {u : List (L ⟶ᵈ L)}
  {d d' m m' : ℤ}

lemma Reach.trans (h : Reach D s E t d m) (h' : Reach E t L u d' m') :
    Reach D s L u (d+d') (m+m') := by
  intro b
  obtain ⟨f,hf,bf⟩ := h b
  obtain ⟨g,hg,bg⟩ := h' b
  refine ⟨g.compose f, ?_, bg.comp bf⟩
  rw [add_comm m, ← Rzn.twist_twist]
  exact (hg.twist m).comp hf

variable {ι : Type*}

lemma anti_map (l : List ι) (f : ι → (D ⟶ᵈ D)) (b) (x) :
    x ∈ anti D (l.map f) b ↔ ∀ i ∈ l, (f i).ev (beth b) x = 0 := by
  simp [anti]

lemma anti_cons (f : D ⟶ᵈ D) (b) (x) :
    x ∈ anti D (f :: s) b ↔ f.ev (beth b) x = 0 ∧ x ∈ anti D s b := by
  simp [anti]

lemma square_anti {X Y : DG} (g : X.Hom Y d)
    (h : Injective g)
    (l : List ι) (a : ι → (X.Hom X)) (c : ι → (Y.Hom Y))
    (sq : ∀ i x, c i (g x) = g (a i x)) (x) :
    (∀ i ∈ l, c i (g x) = 0) ↔ (∀ i ∈ l, a i x = 0) :=
  forall₂_congr fun i _ => by rw [sq]; exact h.eq_iff' (map_zero _)

/-- Reverse a change of presentation, e.g., an iso or a shift. -/
lemma Reach.arrow (l : List ι) (a : ι → (D ⟶ᵈ D)) (c : ι → (E ⟶ᵈ E))
    (p : D.Hom E d)
    (hp : ∀ b, Bijective (p.ev (beth b)))
    (sq : ∀ i, p.pre (a i) = p ≫ᵈ c i) :
    Reach D (l.map a) E (l.map c) (-d) 0 := by
  intro b
  let g := p.ev (beth (arch b))
  let f := g.inverse (hp _)
  refine ⟨f, ?_, ?_⟩
  · rw [Rzn.twist_zero]
    have hom : (real E b).Hom (real D b) g.overQ (seat b) := p.hom_seat b
    apply hom.cancel_inj (hp _).injective
    rw [show g.overQ ∘ₗ f.overQ = LinearMap.id from LinearMap.ext (g.apply_inverse _)]
    exact Rzn.Hom.id
  · have gm (x) : g x ∈ anti D (l.map a) (arch b) ↔ x ∈ anti E (l.map c) (arch b) := by
      rw [anti_map,anti_map]
      exact square_anti g (hp _).injective l
        (fun i => (c i).ev _) (fun i => (a i).ev _)
        (fun i y => by
          have e := congrArg (·.ev (beth (arch b))) (sq i)
          rw [Hom.ev_pre,Hom.ev_post] at e
          exact congr(($(e)) y)) x
    have gf : LeftInverse g f := g.apply_inverse _
    exact ⟨fun x hx => (gm _).mp (by rw [gf]; exact hx), gf.injective.injOn,
      fun x hx => ⟨g x, (gm x).mpr hx, g.inverse_apply _ _⟩⟩

lemma Reach.raise (l : List ι) (a : ι → (D ⟶ᵈ D)) (d : ℤ) :
    Reach (D.raise d) (l.map (fun i => (a i).raise d)) D (l.map a) (-d) 0 := by
  apply Reach.arrow _ _ _ (D.up d) (fun b => D.ev_up_bijective d (beth b))
  intro i
  apply Hom.ext
  simp
  exact (DMat.seq_id _).trans (DMat.id_seq _).symm

end Reach

section Once

variable {F G : Hat ⥤ QP k} (r : Rise F G) (D : Dia Hat)
  (s : List (F ⟶ F))

def Rise.more := r.step.e :: s.map r.up

/-- Suspension at one face, also on the anti-reset parts. -/
lemma one_latch :
    Reach (r.step.Pair D) (s.map (fun f => (r.pass f).pair D))
      (D.map G) ((r.more s).map D.nat) 1 1 := by
  intro b
  let e := arch b
  let g := r.step.latch D e
  have inj : Injective g := r.step.latch_injective D e
  have ex : Exact g ((D.nat r.step.e).ev (beth e)) :=
    r.step.latch_exact D e
  have iff (x) : g x ∈ anti (D.map G) ((r.more s).map D.nat) e ↔
      x ∈ anti (r.step.Pair D) (s.map (fun f => (r.pass f).pair D)) e := by
    rw [Rise.more, List.map_cons, List.map_map, anti_cons, anti_map, anti_map]
    refine (and_iff_right ((ex _).mpr ⟨x,rfl⟩)).trans ?_
    exact square_anti g inj s
      (fun f => ((r.pass f).pair D).ev (beth e))
      (fun f => (D.nat (r.up f)).ev (beth e))
      (fun f x => (r.pass f).latch_natural D e x) x
  refine ⟨g, r.step.latch_seat D b, fun x => (iff x).mpr, inj.injOn, ?_⟩
  intro y hy
  obtain ⟨x,rfl⟩ := (ex y).mp ((anti_cons ..).mp hy).1
  exact ⟨x,(iff x).mp hy,rfl⟩

lemma enter_latch :
    Reach ((D.nat feed).cone.map F) (s.map (D.nat feed).cone.nat)
      (r.step.Pair D) (s.map (fun f => (r.pass f).pair D)) 0 0 := by
  let w := (D.nat feed).mapConeIso F
  exact Reach.arrow _ _ _ w.hom (fun _ => w.ev_bijective _)
    (fun f => (D.nat feed).nat_cone f)

lemma one :
    Reach ((forkCube D).map F) (s.map (forkCube D).nat)
      (D.map G) ((r.more s).map D.nat) 2 1 :=
  (Reach.raise s (D.nat feed).cone.nat (-1)).trans
    ((enter_latch r D s).trans (one_latch r D s))

end Once

section Tower

/-- Certificate recording all suspensions and resets. -/
inductive Tower :
    ℕ → (F : Hat ⥤ QP k) → List (F ⟶ F) →
      (Z : QP k) → List (Z ⟶ Z) → Prop
  | stop (F) (s) : Tower 0 F s (F.obj Hat.root) (s.map (·.app Hat.root))
  | step {n : ℕ} {F G} {s} {Z} {u} (r : Rise F G) :
      Tower n G (r.more s) Z u → Tower (n+1) F s Z u

lemma tower_exists [CharZero k] {X : QP k} {a : QP.trivial k ⟶ X} (n : ℕ)
    {B : QP k} {z : B ⟶ X}
    (h : Gate a z) (F : Env a z) (s : List (F.read ⟶ F.read)) :
    ∃ Z u, Tower n F.read s Z u := by
  induction n generalizing B with
  | zero => exact ⟨_,_,.stop _ _⟩
  | succ n ih =>
    obtain ⟨B',y,G,hy,⟨r⟩⟩ := h.rise F
    obtain ⟨Z,u,t⟩ := ih hy G (r.more s)
    exact ⟨Z,u,.step r t⟩

variable {n : ℕ} {F : Hat ⥤ QP k} {s : List (F ⟶ F)} {Z : QP k} {u : List (Z ⟶ Z)}

lemma Tower.length (t : Tower n F s Z u) :
    u.length = n + s.length := by
  induction t with
  | stop => simp
  | step _ _ ih => simp [ih,Rise.more]; omega

section

variable {C : Type*} [Category C] {A : C} {l : List (A ⟶ A)}

def Resets (l : List (A ⟶ A)) : Prop :=
  (∀ a ∈ l, a ≫ a = a) ∧ ∀ a ∈ l, ∀ b ∈ l, a ≫ b = b ≫ a

lemma Resets.nil : Resets ([] : List (A ⟶ A)) := by simp [Resets]

lemma Resets.cons (h : Resets l) (a : A ⟶ A) (ha : a ≫ a = a)
    (ac : ∀ b ∈ l, a ≫ b = b ≫ a) :
    Resets (a::l) := by
  constructor
  · intro f hf
    rcases List.mem_cons.mp hf with rfl | hf'
    · exact ha
    · exact h.1 f hf'
  · intro f hf g hg
    rcases List.mem_cons.mp hf with rfl | hf' <;> rcases List.mem_cons.mp hg with rfl | hg
    · rfl
    · exact ac g hg
    · exact (ac f hf').symm
    · exact h.2 f hf' g hg

lemma Resets.map {C' : Type*} [Category C'] {A' : C'} (h : Resets l)
    (f : (A ⟶ A) → (A' ⟶ A')) (hf : ∀ a b, f (a ≫ b) = f a ≫ f b) :
    Resets (l.map f) := by
  constructor
  · intro a ha
    obtain ⟨a,ha',rfl⟩ := List.mem_map.mp ha
    rw [← hf,h.1 a ha']
  · intro a ha b hb
    obtain ⟨a,ha',rfl⟩ := List.mem_map.mp ha
    obtain ⟨b,hb',rfl⟩ := List.mem_map.mp hb
    rw [← hf,← hf,h.2 a ha' b hb']

end

lemma Tower.resets (t : Tower n F s Z u) (h : Resets s) : Resets u := by
  induction t with
  | stop => exact h.map _ (fun _ _ => rfl)
  | step r _ ih =>
    apply ih
    exact (h.map _ r.up_comp).cons _ r.step.idempotent
      (fun b hb => by obtain ⟨b,-,rfl⟩ := List.mem_map.mp hb; exact r.up_e b)

lemma Tower.suspend (t : Tower n F s Z u) :
    Reach ((sheet n).map F) (s.map (sheet n).nat)
      (of Z) (u.map ofHom) (2*n-1) n := by
  induction t with
  | stop F s =>
    rw [List.map_map]
    exact Reach.raise s kernelPoint.nat 1
  | @step n F G s Z u r _ ih =>
    rw [sheet_succ, Nat.cast_add, Nat.cast_one,
      show 2*((n : ℤ)+1)-1 = 2 + (2*n-1) by omega, add_comm (n : ℤ)]
    exact (one r (sheet n) s).trans ih

end Tower

section Reader

variable {X : QP k} (S : Reader (QP.trivial k) X) (h : S.a ≠ S.z) (d : ℕ)

/-- Exact projector version. Use any tower of suspensions. -/
theorem reader_reach {Z : QP k} {u}
    (t : Tower (d+1) (initial S h).read [] Z u) :
    Resets u ∧ u.length = d+1 ∧
      Reach (S.W d) [] (of Z) (u.map ofHom) (2*d+1) (d+1) := by
  have a : Reach (S.W d) [] (table S h d) [] 0 0 :=
    Reach.arrow ([] : List Empty) Empty.elim Empty.elim (view S h d).ι
      (fun b => view_bijective S h d b ℚ) (fun i => nomatch i)
  refine ⟨t.resets .nil, t.length, ?_⟩
  have e := a.trans t.suspend
  rw [zero_add, zero_add, Nat.cast_add, Nat.cast_one,
    show 2*((d : ℤ)+1)-1 = 2*d+1 by omega] at e
  exact e

theorem reader_tower [CharZero k] :
    ∃ Z u, Tower (d+1) (initial S h).read [] Z u :=
  tower_exists _ (fun y ⟨x,e⟩ => absurd e (apart h x y)) _ _

-- As in ArcWind (slice).
lemma Reach.slice {D E : Dia (QP k)} {u d m}
    (r : Reach D [] E u d m)
    (b : k →+* Qbar) (i j : ℤ) (e : i + d = j) :
    ∃ g, (D.realizeN b i).Hom ((E.realizeN b j).twist m)
      g (seat b) ∧ Injective g := by
  subst j
  obtain ⟨f,h,hf⟩ := r b
  have all (x) : x ∈ anti D [] (arch b) := by simp [anti]
  let g : ((D.pt (arch b)).B ℚ).Hom ((E.pt (arch b)).B ℚ) d := f
  refine ⟨g.sliceMapQ i _ rfl, ?_, fun _ _ e =>
    Subtype.ext (hf.injOn (all _) (all _) (congrArg Subtype.val e))⟩
  apply ((E.hom_sliceIn b _).twist m).cancel_inj (DG.sliceIn_injective ..)
  exact h.comp (D.hom_sliceIn b i)

include h in
theorem finish :
    ∃ Z : QP k, ∀ (b : k →+* Qbar) (n : ℤ), ∃ f,
      ((S.W d).realizeN b n).Hom ((Z.realizeN b (n + 2*d + 1)).twist (d+1)) f (seat b) ∧
      Injective f := by
  by_cases hz : CharZero k
  · obtain ⟨Z,u,t⟩ := reader_tower S h d
    exact ⟨Z, fun b n => (reader_reach S h d t).2.2.slice b n _ (by omega)⟩
  · refine ⟨X, fun b => ?_⟩
    let := b.toAlgebra
    exact (hz (CharZero.of_module Qbar)).elim

end Reader

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Bar.RaiseCell
