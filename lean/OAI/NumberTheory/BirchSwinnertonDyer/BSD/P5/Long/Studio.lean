module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Long.Scene.Gaps
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Long.Setting.Spice
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Rack.DeluxeAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Long.Setting.Routes

/-!
# Price studio
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Long

open CategoryTheory P3.Stars P4
open Depth _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Rack
open Slice.Test (Fit)

/-! ### Boxes -/

namespace Setting
variable (g : Setting) {n : ℤ} {A : Plaza}

def wall (r j : ℕ) : Set ℝ :=
  if r ≤ j then Set.Iic 0 else Set.Iio 0

lemma wall_ord (r j) : (wall r j).OrdConnected := by unfold wall; split <;> infer_instance

lemma early_wall (r j : ℕ) :
    g.early r j = {t | t (g.ordinary r) - t (g.ordinary j) ∈ wall r j} := by
  ext z
  change Relay.earlier (z ∘ g.ordinary) r j ↔ _
  by_cases le : r ≤ j
  · simp [Relay.earlier_iff_le le, wall, le]
  · simp [Relay.earlier_iff_lt (not_le.mp le), wall, le]

variable {r : ℕ} (hr : r ∈ A)
include hr

lemma box_room : BoxSector (A.map g.ordinary) (g.ordinary r) (g.room A r) := by
  rw [show g.room A r = ⋂ i ∈ A, g.early r i by
    ext; simp only [Set.mem_iInter]
    exact ⟨fun h => h.2,fun h => ⟨hr,h⟩⟩]
  simp_rw [early_wall]
  have m := Finset.mem_map_of_mem g.ordinary hr
  exact .biInter m fun _ hi => .interval_rev m (Finset.mem_map_of_mem _ hi) (wall_ord ..)

lemma box_zone : BoxSector (A.map g.ordinary) (g.ordinary r) (g.zone A r) := by
  rw [show g.zone A r = g.room A r ∩
      ⋂ i ∈ A, {z | z (g.ordinary i) - z (g.ordinary r) ≤ g.T} by
    ext
    simp only [Set.mem_inter_iff,Set.mem_iInter,_root_.Set.mem_ofPred_eq]
    exact ⟨fun h => ⟨h.1,fun _ hi => h.2 _ hi _ hr⟩,
      fun h => ⟨h.1,fun i hi j hj =>
        (sub_le_sub_left (Relay.earlier.le (h.1.2 _ hj)) _).trans (h.2 i hi)⟩⟩]
  have m := Finset.mem_map_of_mem g.ordinary hr
  exact (g.box_room hr).inter (.biInter m fun _ hi =>
    .le (Finset.mem_map_of_mem _ hi) m _)

lemma box_time {w : Set ℝ} (ord : w.OrdConnected) :
    BoxSector (g.sheet A) (g.ordinary r) (g.time r ⁻¹' w) :=
  .interval_rev (g.here hr) (g.probe_sheet _) ord

lemma box_floor : BoxSector (g.sheet A) (g.ordinary r) (g.floor A r) :=
  ((g.box_room hr).mono (g.map_sheet _)).inter
    (g.box_time hr Set.ordConnected_Icc)

omit hr

lemma box_net (i : Rope.Center n) (t : g.Tags) :
    BoxSector (g.sheet (Relay.initial n)) (g.ordinary i) (g.net i t) :=
  ((g.box_zone i.property).mono (g.map_sheet _)).inter
    (g.box_time i.property ((g.bin t).ord))

lemma box_dry (A) : BoxSector (g.sheet A) g.probe (g.dry A) := by
  simp only [dry, _root_.Set.ofPred_forall]
  exact .biInter (g.probe_sheet _) fun _ hr => .gt (g.here hr) (g.probe_sheet _) _

end Setting

namespace Scene

open Setting

lemma box_rect (s : Scene) (p : Page) (u : s.Addr) :
    BoxSector s.sheet (s.axis u.2) (s.rect p u).set :=
  ((s.g.box_room u.2.property).mono (s.g.map_sheet _)).inter
    (s.g.box_time u.2.property ((s.bin p u.1).ord))

variable {I J : Type}

abbrev timebase (s : I → Scene) := fun i => (s i).g.T

/-- Size on a family of scenes. -/
abbrev Modest (s : I → Scene) := Lin (timebase s) (fun i => (s i).n)

variable {s : I → Scene}

lemma Modest.nat (m : Modest s) : Lin (timebase s) (fun i => (s i).n.toNat) :=
  m.abs.of_le' fun i => by
    rw [Nat.abs_cast]
    norm_cast; rw [abs_eq_max_neg]; omega

lemma Modest.reindex (m : Modest s) (v : J → I) : Modest (s ∘ v) := m.comp v

lemma Modest.fit (m : Modest s)
    {p : I → Aster ℝ Unit → Prop} {d : ∀ i, Slice.Test (p i)}
    (h : ∀ i, (s i).g.Stock (s i).n (d i)) :
    Fit (timebase s) d :=
  Setting.stock_fit _ m (Lin.refl _) h

lemma Modest.wide (m : Modest s) (a : ∀ i, (s i).Canopy) :
    Fit (timebase s) (fun i => (a i).wide) :=
  m.fit fun i => (a i).wide_stock

lemma Modest.market (m : Modest s) : Fit (timebase s) (fun i => (s i).base) :=
  m.fit (fun i => (s i).roof.stock)

lemma wet_ctl (s : I → Scene) :
    Gate.Control (timebase s) (fun i => (s i).g.wetGate) :=
  Gate.Control.intervalCut (d:=fun _ => 0.003) (fun i => (2*(s i).g.T-3)-0.002)
    (fun i => 4*(s i).g.T+0.002) (fun _ => by norm_num) (ExpLin.const ..)

variable {C : Type*} [Category* C] [Preadditive C] [RankCat C] [Price C]

lemma hip_chain {R : I → Rack} {W : I → Job → Window}
    {X : ∀ i, Pond (R i).domain (W i) C}
    {a d : ∀ i, Test (R i)} {T : I → ℝ}
    (q : Rapid T b₀ X) {p : ∀ i, Rack.Chain (R i) Job}
    (fit : Fit T (fun i => (p i).add (d i)))
    (ctl : Gate.Control T (fun i => (p i).gate))
    (ok : ∀ i, (p i).Ok (W i) (d i))
    (g : ∀ i, (a i).Graft (d i) (p i).j) :
    Hip q (fun i => Rack.Chain.run (X i) (ok i) (g i)) := by
  have f := fit.of_graft (fun i => (ok i).lift (g i))
  have t := q.hip_run (t := fun i => (p i).t) fit
    (fit.clipped Gate.Control.all)
    (fun i => (ok i).tok) (fun i => (ok i).lift (g i))
  have u := q.hip_run (t := fun i => (p i).u) f (f.clipped ctl)
    (fun i => (ok i).uBase (g i)) (fun i => (ok i).extendBase (g i))
  exact (q.hip_graft fit (fun i => (ok i).extend)).comp (t.comp u)

abbrev Display (s : Scene) := s.roof.rack.Test

namespace Booth
variable {d : Scene}
omit [RankCat C] [Price C]

def mark (b : d.Booth C) (a : d.Display) (A : d.Region) : End (b.Y.obj a) :=
  b.Y.cut a A.set

lemma mark_inter (b : d.Booth C) {a : d.Display} (sub : d.sheet ⊆ a.face) (A B) :
    b.mark a (A ∩ B) = b.mark a A * b.mark a B :=
  (b.laws.cut_inter (A.sec.mono sub) (B.sec.mono sub)).trans
    (b.laws.toLaws.cut_comm (A.sec.mono sub) (B.sec.mono sub))

end Booth

structure Studio (I : Type) (C : Type*) [Category* C] [Preadditive C] [RankCat C] [Price C] where
  s : I → Scene
  m : Modest s
  b : ∀ i, (s i).Booth C
  q : Rapid (timebase s) b₀ (fun i => (b i).Y)

namespace Studio

open SharedCat Depth.RankCat

variable (g : Studio I C)

def via (v : J → I) : Studio J C :=
  ⟨_,g.m.reindex v,fun j => g.b (v j),g.q.comp v⟩

abbrev T := timebase g.s
abbrev cap := fun i => rk (𝟙 (g.b i).X)

/-- Deluxe approximations at any relative rank tolerance,
measured against full ambient floor. -/
abbrev Top (f : ∀ i, (g.b i).Op) :=
  Classy g.q g.cap f

section
variable {j : I → ℕ} {A : I → Plaza}
    (e : ∀ i, Adds (j i) (A i) (g.s i).floor)

lemma add : Hip g.q (fun i => (g.b i).Y.add (e i)) :=
  g.q.hip_graft g.m.market fun i => (g.s i).g.market_graft (e i)

lemma pay {r : I → ℕ} (hr : ∀ i, r i ∈ A i) :
    Hip g.q (fun i => (g.b i).Y.pay (e i) (hr i)) := by
  have ok := fun i => (g.s i).g.market_job (e i) (hr i)
  refine hip_chain g.q ?_ (wet_ctl _) ok (fun i => (g.s i).g.market_graft (e i))
  exact g.m.fit fun i => stock_sprig (ok i) (g.s i).roof.stock
    (in_next _ (e i).mem) .aux

end

lemma reset (r j : ∀ i, (g.s i).Node) :
    Hip g.q (fun i => (g.b i).reset (r i) (j i)) := by
  let H i := (g.s i).job (r i) (j i)
  refine Deluxe.cases H ?_
    (Deluxe.zero.congr fun i => ((g.b i.1).reset_no i.2).symm)
  let v : Subtype H → I := Subtype.val
  have e := fun i => Adds.of_mem (j (v i)).property
  exact (((g.via v).pay e (fun i => erased i.2.2)).comp ((g.via v).add e)).congr fun i =>
    ((g.b (v i)).reset_eq i.2 _ _).symm

section

variable {y : ∀ i, (g.s i).Display} (fit : Fit g.T y)
  (sub : ∀ i, (g.s i).sheet ⊆ (y i).face)

include fit sub

lemma first (t r : ∀ i, (g.s i).Node) :
    Hip g.q (fun i => (g.b i).mark (y i) ((g.s i).first (t i) (r i))) :=
  (g.q.hip_interval fit
    (fun i => sub i ((g.s i).here (t i))) (fun i => sub i ((g.s i).here (r i)))
    (fun i => wall_ord (t i) (r i))).congr fun i =>
      congrArg ((g.b i).Y.cut (y i)) ((g.s i).g.early_wall ..).symm

variable (p : Page)

lemma on (a : ∀ i, (g.s i).Slot) (t : ∀ i, (g.s i).Node) :
    Hip g.q (fun i => (g.b i).mark (y i) ((g.s i).on p (a i) (t i))) :=
  g.q.hip_interval fit (fun i => sub i ((g.s i).here _)) (fun i => sub i ((g.s i).probe))
    (fun i => ((g.s i).bin p (a i)).ord)

lemma door (a : ∀ i, (g.s i).Slot) (r t : ∀ i, (g.s i).Node) :
    Hip g.q (fun i => (g.b i).mark (y i) ((g.s i).door p (a i) (r i) (t i))) :=
  ((g.first fit sub t r).mul (g.on fit sub p a t)).congr fun i => ((g.b i).mark_inter (sub i) _ _).symm

end

variable (p : Page)

lemma rect (u : ∀ i, (g.s i).Addr) :
    g.Top (fun i => (g.b i).cut ((g.s i).rect p (u i))) :=
  g.q.classy_box _ g.m.market (fun i => (g.s i).box_rect ..)

lemma fare {k : I → ℕ} (w : ∀ i, (g.s i).Path (k i)) (v : ∀ i, (g.s i).Addr) :
    Hip g.q (fun i => (g.b i).fare p (w i) (v i)) :=
  (g.door g.m.market (fun _ => Finset.Subset.rfl) p (fun i => (v i).1) (fun i => (w i).r 0) (fun i => (v i).2)).mul <|
    (Deluxe.zero.ite (g.reset (fun i => (w i).r 1) (fun i => (v i).2)) (fun i => k i = 0)).sub
      (g.reset (fun i => (w i).r 0) (fun i => (v i).2))

end Studio

/-! ### Chains for slotting and moving the roots -/

/-- A path with a next move. -/
structure Move (s : Scene) where
  k : ℕ
  w : s.Path k
  v : s.Addr

namespace Path
variable {s : Scene}

def moves : {k : ℕ} → s.Path k → List (Move s)
  | 0, _ => []
  | k+1, w => ⟨k,Fin.tail w,w 0⟩ :: moves (Fin.tail w)

variable {k : ℕ} (p : Page) (w : s.Path k)

lemma moves_length : w.moves.length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [moves,ih]

lemma moves_push (v) : (w.push v).moves = ⟨k,w,v⟩ :: w.moves := by
  rw [moves,push,Fin.tail_cons]; rfl

variable (b : s.Booth C)
omit [RankCat C] [Price C]

lemma root_chain : b.root p w =
    (w.moves.map (fun m => b.fare p m.w m.v)).prod * b.cut (s.rect p (w.read k)) := by
  induction k with
  | zero => rw [moves,List.map_nil,List.prod_nil,one_mul]; rfl
  | succ k ih =>
    obtain ⟨u,v,rfl⟩ := cases_push w
    rw [b.root_push,ih,moves_push,read_push,List.map_cons,List.prod_cons,mul_assoc]

lemma trace_chain {y : s.Display} (sub : s.sheet ⊆ y.face) :
    b.mark y (w.trace p) =
    (w.moves.map (fun m => b.mark y (s.door p m.v.1 (m.w.r 0) m.v.2))).prod *
      b.mark y (s.on p (w.a k) (w.r k)) := by
  induction k with
  | zero => rw [moves,List.map_nil,List.prod_nil,one_mul]; rfl
  | succ k ih =>
    obtain ⟨u,v,rfl⟩ := cases_push w
    rw [trace_push,b.mark_inter sub,ih,
      moves_push,a_push,r_push,List.map_cons,List.prod_cons,mul_assoc]

end Path

namespace Studio

variable (g : Studio I C) (p : Page) {k : I → ℕ}
  (short : Sublin g.T (fun i => k i)) (w : ∀ i, (g.s i).Path (k i))
include short

lemma root :
    g.Top (fun i => (g.b i).root p (w i)) := by
  have toll := Deluxe.short_prod (q := g.q)
    (F := fun i (m : (g.s i).Move) => (g.b i).fare p m.w m.v)
    (l := fun i => (w i).moves) (by simpa only [Path.moves_length])
    ((g.via (fun j : Σ i, (g.s i).Move => j.1)).fare p (k := fun j => j.2.k) (fun j => j.2.w) (fun j => j.2.v))
  exact ((toll.classy _).mul (g.rect p (fun i => (w i).read (k i)))).congr
    fun i => (Path.root_chain ..).symm

lemma trace {y : ∀ i, (g.s i).Display} (fit : Fit g.T y)
    (sub : ∀ i, (g.s i).sheet ⊆ (y i).face) :
    Classy g.q g.cap (fun i => (g.b i).mark (y i) ((w i).trace p)) := by
  have toll := Deluxe.short_prod (q := g.q)
    (F := fun i (m : (g.s i).Move) =>
      (g.b i).mark (y i) ((g.s i).door p m.v.1 (m.w.r 0) m.v.2))
    (l := fun i => (w i).moves) (by simpa only [Path.moves_length])
    ((g.via Sigma.fst).door (fit.comp _) (fun j => sub _) p _ _ _)
  exact ((toll.mul (g.on fit sub p _ _).layer).classy _).congr fun i =>
    ((w i).trace_chain p _ (sub i)).symm

end Studio
end Scene
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Long
