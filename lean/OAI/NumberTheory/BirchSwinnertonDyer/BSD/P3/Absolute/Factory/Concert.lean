module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Absolute.Factory.Ticket

/-!
# Playing full jets on the completion
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Set _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Absolute.Factory

open P2 Raw SharedCat Filter
open scoped Cut Classical FastTower

variable {C : P4.Context} {b : Cabin C} {p : Nat.Primes} {D E : Sheet C} {a a' : Spokes} {M : FAb}


open Opposite

set_option backward.isDefEq.respectTransparency false in
private lemma surj_limit {A : Type*} [Category* A] [Abelian A] [HasCountableLimits A]
    [SubobjectComplete A]
    [LengthInf A] [LengthInf.Continuous A] [Replete A] [CountableAB4Star A]
    {X Y : ℕᵒᵖ ⥤ A} {x : Cone X} {y : Cone Y} (hx : IsLimit x) (hy : IsLimit y)
    (h : FinTower X) (f : X ⟶ Y) (hf : ∀ n, Epi (f.app n)) (g : x.pt ⟶ y.pt)
    (w : ∀ n, g ≫ y.π.app n = x.π.app n ≫ f.app n) : Epi g := by
  have := h.epi f hf
  let i : limit X ≅ x.pt := (limit.isLimit X).conePointUniqueUpToIso hx
  let j : limit Y ≅ y.pt := (limit.isLimit Y).conePointUniqueUpToIso hy
  have eq : i.hom ≫ g = limMap f ≫ j.hom := by
    change hx.lift (limit.cone X) ≫ g = limMap f ≫ hy.lift (limit.cone Y)
    refine hy.hom_ext fun n => ?_
    rw [Category.assoc,w,hx.fac_assoc,Category.assoc,hy.fac]
    exact (limMap_π f n).symm
  exact epi_of_epi_fac eq

namespace Band

variable (S : Band b p M)
variable {U : ZoneAt p} {l l' : ℝ} {n m : ℕ}

abbrev hall (D : Sheet C) (a : Spokes) :=
  S.B.finish.obj (floor b p a) (tick b p D)

section
variable (h : b.Covers D a)

lemma prefix_exists (l : ℝ) :
    ∃ f : S.hall D a ⟶ (tune p D a M).B 0 l,
      ∀ {n} (k : S.Cue a ⊤ l n), f = S.B.π (floor b p a) (tick b p D) n ≫ S.ticket h k := by
  have step {n m} (r : n ≤ m) (k : S.Cue a ⊤ l m) (k' : S.Cue a ⊤ l n) :
      S.B.π (floor b p a) (tick b p D) m ≫ S.ticket h k =
        S.B.π (floor b p a) (tick b p D) n ≫ S.ticket h k' := by
    rw [← S.B.π_step _ _ r, Category.assoc, ← S.ticket_tr h k k' le_rfl]
    simp
  obtain ⟨n,k⟩ := (S.eventually_cue h ⊤ l).exists
  refine ⟨S.B.π (floor b p a) (tick b p D) n ≫ S.ticket h k, fun {m} k' => ?_⟩
  rcases le_total m n with r | r
  · exact step r k k'
  · exact (step r k' k).symm

/-- Completion to regular jet, characterized by the ticket plays. -/
def concert : S.hall D a ⟶ (tune p D a M).J 0 :=
  (tune p D a M).jetLift (fun l => (S.prefix_exists h l).choose) (by
    intro l l' e
    obtain ⟨n,k,k'⟩ := ((S.eventually_cue h ⊤ l).and (S.eventually_cue h ⊤ l')).exists
    rw [(S.prefix_exists h _).choose_spec k,(S.prefix_exists h _).choose_spec k',
      Category.assoc,S.ticket_tr h k' k e le_rfl,Ledger.res,Ledger.tr_id,Category.id_comp])

@[reassoc] lemma concert_π (k : S.Cue a ⊤ l n) :
    S.concert h ≫ (tune p D a M).jetπ 0 l = S.B.π (floor b p a) (tick b p D) n ≫ S.ticket h k := by
  rw [concert,(tune p D a M).jetLift_π,(S.prefix_exists h _).choose_spec k]

include h in
private lemma cues : ∃ f : ℕ → ℕ, Monotone f ∧ (∀ k, k ≤ f k) ∧
    ∀ k : ℕ, S.Cue a ⊤ k (f k) := by
  choose g hg using fun k : ℕ => eventually_atTop.mp (S.eventually_cue h ⊤ k)
  exact ⟨fun k => max k (partialSups g k),monotone_id.sup ((partialSups g).monotone),
    fun _ => le_max_left ..,fun k => hg k _ ((le_partialSups g k).trans (le_max_right ..))⟩

lemma concert_epi : Epi (S.concert h) := by
  obtain ⟨f,fm,hi,k⟩ := S.cues h
  have := fm.final_functor_iff.mpr (fun n => ⟨n,hi n⟩)
  let cast : Monotone (fun n : ℕ => (n : ℝ)) := fun _ _ t => Nat.cast_le.mpr t
  let X := S.B.tower (floor b p a) (tick b p D)
  let Y := tune p D a M
  let φ : fm.functor.op ⋙ X ⟶ cast.functor.op ⋙ Y.jetSystem 0 :=
    ⟨fun n => S.ticket h (k n.unop), fun _ _ α =>
      (S.ticket_tr h _ _ (cast (leOfHom α.unop))
        ((floor b p a).step (fm (leOfHom α.unop))).le).symm⟩
  exact surj_limit
    ((Functor.Initial.isLimitWhiskerEquiv fm.functor.op _).symm (limit.isLimit X))
    (Y.jetTowerLimit 0 cast (fun _ => exists_nat_ge _))
    (fun n => S.sound.ft (tick_good ..) (op (f n.unop))) φ
    (fun n => S.ticket_epi h (k n.unop)) _
    (fun n => S.concert_π h (k n.unop))

lemma concert_pass (s : Pass D E a a') (h' : b.Covers E a') :
    S.concert h ≫ (flow p D E a a' M).mapJ (clear s p M) =
      S.B.finish.tr (floor_le b p s.star) (tick_mono b p s.sheet) ≫ S.concert h' := by
  apply (tune p E a' M).jet_ext
  intro l'
  rcases le_total 0 l' with e|e
  · obtain ⟨l,f,g⟩ := sees s h h' p M e
    obtain ⟨n,k,k'⟩ := ((S.eventually_cue h ⊤ l).and (S.eventually_cue h' ⊤ l')).exists
    rw [Category.assoc,P4.Wide.Band.Hom.mapJ_π _ _ f,S.concert_π_assoc h k,
      S.ticket_pass s h h' k k' f g, Category.assoc, S.concert_π h' k', S.B.tr_π_assoc]
  · exact ((tune p E a' M).empty e).eq_of_tgt ..

end

def overture (hr : b.Room D) (P : Runs b.I p) :
    D.W.obj M.obj ⟶ S.B.finish.obj P (tick b p D) :=
  S.B.lift (fun _ => S.hammer hr _) (fun _ => S.hammer_res ..)

@[reassoc] lemma overture_π (hr : b.Room D) (P : Runs b.I p) (n) :
    S.overture hr P ≫ S.B.π P (tick b p D) n = S.hammer hr (P.stage n) :=
  S.B.lift_π ..

lemma overture_iso (hr : b.Room D) {P : Runs b.I p} (e : P.active = ∅) :
    IsIso (S.overture hr P) := by
  have := S.B.π_empty e (tick b p D)
  have := S.hammer_iso hr (P := P.stage 0) e
  exact IsIso.of_isIso_fac_right (S.overture_π hr P 0)

@[reassoc] lemma overture_res (hr : b.Room D) {P Q : Runs b.I p} (r : P ≤ Q) :
    S.overture hr P ≫ S.B.finish.res r _ = S.overture hr Q := by
  refine S.B.finish_ext fun n => ?_
  rw [Category.assoc,S.B.tr_π,overture_π_assoc,hammer_res,overture_π]

lemma overture_concert (h : b.Covers D a) :
    S.overture h.room _ ≫ S.concert h ≫ (tune p D a M).jetι 0 =
      D.trigger a M ≫ (D.wide a M).expand (v p) := by
  obtain ⟨j,ji,hj⟩ := S.hammer_jet h
  rw [← Category.assoc, ← ji]
  congr 1
  apply (tune p D a M).jet_ext
  intro l
  obtain ⟨n,k⟩ := (S.eventually_cue h ⊤ l).exists
  rw [Category.assoc,S.concert_π h k,overture_π_assoc,hj]

open Subobject

abbrev mute (P : Runs b.I p) (D : Sheet C) (a : Spokes) :=
  ⨆ e ∈ harp b p a, S.B.finish.ideal P (tick b p D) e

abbrev soft (P : Box b.I p) (D : Sheet C) (a : Spokes) :=
  ⨆ e ∈ harp b p a, S.B.ideal P (tick b p D) e

variable {P : Runs b.I p}

lemma thread_mute (r : floor b p a ≤ P) (D : Sheet C) :
    Thread (S.B.tower P (tick b p D)) (S.mute P D a) (fun n => S.soft (P.stage n.unop) D a) := by
  let H := {i // i ∈ harp b p a}
  have : Finite H := (List.finite_toSet _).to_subtype
  simpa only [iSup_subtype (p := fun i => i ∈ harp b p a)] using! Thread.iSup
    (U := fun i : {i // i ∈ harp b p a} => S.B.finish.ideal P (tick b p D) i)
    (u := fun i n => S.B.ideal (P.stage n.unop) (tick b p D) i)
    (S.sound.ft (tick_good ..))
    (fun i => S.sound.thread_ideal (tick_good ..) ((internal i.property).grow r.1))

lemma mute_le (h : b.Covers D a) :
    S.mute (floor b p a) D a ≤ kernelSubobject (S.concert h) := by
  rw [le_kernel_iff]
  refine (tune p D a M).jet_ext fun l => ?_
  obtain ⟨n,k⟩ := (S.eventually_cue h ⊤ l).exists
  rw [Category.assoc,S.concert_π h k,zero_comp, ← le_kernel_iff,kernel_comp,
    ← push_le_iff_le_pull,S.ticket_trace]
  exact ((S.thread_mute le_rfl D).proj (op n)).trans
    (iSup₂_le fun e he => le_iSup₂_of_le e (List.mem_cons_of_mem _ he) le_rfl)

lemma listen_prefix (h : b.Covers D a) (r : floor b p a ≤ P) (g : Over (P.d (b.axis a.root)) U)
    {V : Subobject (S.hall D a)} (m : ℕ)
    (w : V ≤ kernelSubobject
      (S.concert h ≫ (tune p D a M).jetπ 0 m ≫ h.look M (v p) U 0 m)) :
    (V.push (S.B.finish.res r _)).push (S.B.π P (tick b p D) m) ≤
      S.soft (P.stage m) D a := by
  obtain ⟨n,k,u,ge⟩ := ((S.eventually_cue h ⊤ m).and
    ((S.eventually_cue h U m).and (eventually_ge_atTop m))).exists
  rw [S.concert_π_assoc h k, kernel_comp, ← push_le_iff_le_pull, S.look_trace h k u] at w
  rw [← push_comp, S.B.tr_π, ← S.B.π_step _ _ ge, Category.assoc, Ledger.tr_comp, push_comp]
  refine (push_mono _ w).trans ?_
  rw [push_le_iff_le_pull]
  refine iSup₂_le fun e he => ?_
  rw [← push_le_iff_le_pull]
  apply (S.B.forward ..).trans
  rcases List.mem_cons.mp he with rfl|he
  · refine (S.B.anti (pin_mono (g.le m))).trans ?_
    exact (S.sound.hit (P := P.stage m) (tick_good ..) (r.1 (on a.root_mem))).le.trans bot_le
  · exact le_iSup₂_of_le e he le_rfl

/-- Kernel estimate localised at a root zone. -/
lemma listen (h : b.Covers D a) (r : floor b p a ≤ P) (g : Over (P.d (b.axis a.root)) U)
    {V : Subobject (S.hall D a)}
    (w : ∀ l, V ≤ kernelSubobject
      (S.concert h ≫ (tune p D a M).jetπ 0 l ≫ h.look M (v p) U 0 l)) :
    V ≤ (S.mute P D a).pull (S.B.finish.res r _) := by
  rw [← push_le_iff_le_pull]
  refine (S.thread_mute r D).le_iff.mpr ?_
  rintro ⟨m⟩
  exact S.listen_prefix h r g m (w _)

lemma concert_kernel (h : b.Covers D a) :
    kernelSubobject (S.concert h) = S.mute (floor b p a) D a := by
  refine le_antisymm ?_ (S.mute_le h)
  have w := S.listen h le_rfl (over_top _) (V := kernelSubobject (S.concert h))
    (fun _ => by rw [kernel_comp]; exact kernel_le_pull ..)
  rwa [Ledger.res,Ledger.tr_id,pull_id] at w

end Band
end BSD.P3.Absolute.Factory

end OAI.NumberTheory.BirchSwinnertonDyer
