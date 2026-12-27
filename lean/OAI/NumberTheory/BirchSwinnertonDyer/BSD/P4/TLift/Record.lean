module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Station.Shows
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.ShowsEta

/-!
# Sensor records

Section-level matrix certificates; cf. `Station.Shows` at the operation level.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.TLift
open _root_.CategoryTheory CategoryTheory P2 Log

open SharedCat

variable {α I : Type} {R : Realization} [R.World] {b : Budget α} {B : α → AxBlock ℝ I}
variable {T : Type} [AddCommGroup T] [PartialOrder T] [IsOrderedAddMonoid T]
variable [Finite I] [LinearOrder I] {D : Dial b I T}

variable {S : Station R B D} {ps qs : List (Cut T)} {d e u : T}
variable {x y z : α → Wrd I}

abbrev sheet (S : Station R B D) (ps : List (Cut T)) (x : α → Wrd I) (d : T) :=
  (Γ (S.slot x ps)).obj d

abbrev raise (S : Station R B D) (ps : List (Cut T)) (x : α → Wrd I) (h : d ≤ e) :
    sheet S ps x d ⟶ sheet S ps x e :=
  (Γ (S.slot x ps)).map (homOfLE h)

abbrev toSheet (S : Station R B D) (ps : List (Cut T)) (x : α → Wrd I) (d : T) :
    sheet S [] x d ⟶ sheet S ps x d :=
  (Γmap (QSlot.π (S.X x) ps)).app d

variable (s : Sonde R b B)

abbrev landing (D : Dial b I T) (ps : List (Cut T)) (x : α → Wrd I) :=
  s.sense.slot (x s.i) (s.cuts D ps)

abbrev desk (D : Dial b I T) (ps : List (Cut T)) (x : α → Wrd I) (d : T) :=
  (Γ (landing s D ps x)).obj (s.tw D d)

abbrev toDesk (D : Dial b I T) (ps : List (Cut T)) (x : α → Wrd I) (d : T) :
    desk s D [] x d ⟶ desk s D ps x d :=
  (Γmap (QSlot.π (s.sense.X (x s.i)) (s.cuts D ps))).app _

abbrev view (hx : S.Slot ps x) (d : T) :
    Rig (Obj.change s.change) (desk s D ps x d) :=
  ⟨sheet S ps x d, (hx.test s).app d⟩

def see (hx : S.Slot ps x) (hy : S.Slot qs y)
    (f : sheet S ps x d ⟶ sheet S qs y e) :
    desk s D ps x d ⟶ desk s D qs y e :=
  (view s hx d).ap (view s hy e) f

section
variable {rs : List (Cut T)}
variable (hx : S.Slot ps x) (hy : S.Slot qs y) (hz : S.Slot rs z)

lemma see_comp (f : sheet S ps x d ⟶ sheet S qs y e)
    (g : sheet S qs y e ⟶ sheet S rs z u) :
    see s hx hz (f ≫ g) = see s hx hy f ≫ see s hy hz g :=
  Rig.ap_comp (view s hx d) (view s hy e) (view s hz u) f g

lemma see_id (d : T) :
    see s hx hx (𝟙 (sheet S ps x d)) = 𝟙 _ :=
  Rig.ap_id (view s hx d)

lemma see_toSheet (hx₀ : S.Slot [] x) (d : T) :
    see s hx₀ hx (toSheet S ps x d) = toDesk s D ps x d := by
  rw [see, Rig.ap_eq_iff]
  exact (S.scan hx.valid).natRel_π hx.reg hx.regSense s d

end

/-- At this sensor, the arithmetic arrow is obtained, in sections,
from a sensor operation with the given matrix test. -/
structure Record (K : WKey I → Prop)
    (f : sheet S ps x d ⟶ sheet S ps y e)
    (M : s.sense.TestMat (x s.i) (y s.i)) : Prop where
  src : S.Slot ps x
  tgt : S.Slot ps y
  witness : ∃ c, ∃ h : s.tw D d + c ≤ s.tw D e,
    ∃ g : Sat (landing s D ps x) (landing s D ps y) c,
      s.sense.Shows K g M ∧ see s src tgt f = g.Γ.app _ _ h

namespace Record

variable {s} {K : WKey I → Prop} {L : (I → GQ) → Prop}
variable {f f' : sheet S ps x d ⟶ sheet S ps y e}
variable {M M' : s.sense.TestMat (x s.i) (y s.i)}

lemma ofShows {a : Sat (S.slot x ps) (S.slot y ps) u}
    (ha : S.Shows s K a M) (h : d + u ≤ e) :
    Record s K (a.Γ.app d e h) M := by
  obtain ⟨_, i, hr, hs⟩ := ha.matches'
  refine ⟨ha.src, ha.tgt, _, hr.fee h, i, hs, ?_⟩
  rw [see, Rig.ap_eq_iff]
  exact hr.comm _ _ h


lemma comp {g : sheet S ps y e ⟶ sheet S ps z u}
    {N : s.sense.TestMat (y s.i) (z s.i)}
    (hf : Record s K f M) (hg : Record s K g N) :
    Record s K (f ≫ g) (fun l => N l * M l) := by
  obtain ⟨c,h,i,hi,hf'⟩ := hf.witness
  obtain ⟨b',k,j,hj,hg'⟩ := hg.witness
  have fee : s.tw D d + (c+b') ≤ s.tw D u := by
    rw [← add_assoc]; exact (add_le_add_left h _).trans k
  refine ⟨hf.src, hg.tgt, _, fee, i.comp j, hi.comp hj, ?_⟩
  rw [see_comp _ _ hf.tgt, hf', hg', Sat.Γ_comp, Sat.comp_app _ _ h k]

/-- Accuracy pins down the slot operation, hence the sensed arrow. -/
lemma force {c : STw s.p I} {i : Sat (landing s D ps x) (landing s D ps y) c}
    (hf : Record s K f M) (hi : s.sense.Shows K i M')
    (acc : s.sense.Accurate K (s.cuts D ps) L)
    (agree : ∀ l, L l → M l = M' l)
    (h : s.tw D d + c ≤ s.tw D e) :
    see s hf.src hf.tgt f = i.Γ.app _ _ h := by
  obtain ⟨a,k,j,hj,hf'⟩ := hf.witness
  have eq := acc.eq (hj.relax (le_sub_iff_add_le'.mpr k))
    (hi.relax (le_sub_iff_add_le'.mpr h)) agree
  rw [hf']
  exact congrArg (fun g => g.Γ.app _ _ (le_sub_iff_add_le'.mp le_rfl)) eq


lemma same (hf : Record s K f M) (hf' : Record s K f' M')
    (acc : s.sense.Accurate K (s.cuts D ps) L)
    (agree : ∀ l, L l → M l = M' l) :
    (Obj.change s.change).map f = (Obj.change s.change).map f' := by
  obtain ⟨_,h,i,hi,he⟩ := hf'.witness
  have := (hf.force hi acc agree h).trans he.symm
  unfold see Rig.ap at this
  exact (cancel_mono _).mp ((cancel_epi _).mp this)

lemma scalar {f : sheet S ps x d ⟶ sheet S ps x e}
    {M : s.sense.TestMat (x s.i) (x s.i)}
    (hf : Record s K f M)
    {r : sheet S ps x e ⟶ sheet S ps x d}
    {h : d ≤ e} (hr : raise S ps x h ≫ r = 𝟙 _)
    (acc : s.sense.Accurate K (s.cuts D ps) L)
    (k : ℤ) (agree : ∀ l, L l → M l = k • 1) :
    (Obj.change s.change).map (f ≫ r) = k • 𝟙 _ := by
  have i : Record s K (k • raise S ps x h) (k • (1 : s.sense.TestMat (x s.i) (x s.i))) := by
    have u : S.Shows s K (Sat.id (S.slot x ps)) 1 := .id hf.src
    have := ofShows (u.zsmul k) (by simpa using h : d + 0 ≤ e)
    rw [Sat.Γ_zsmul, Sat.Γ_id, Sat.zsmul_app] at this
    exact this
  rw [Functor.map_comp, hf.same i acc agree, ← Functor.map_comp,
    Preadditive.zsmul_comp, hr, Functor.map_zsmul, CategoryTheory.Functor.map_id]


end Record

/-- Two slots can communicate through the uncut sheet.
Split on the input side one way, on the output side the other way. -/
structure Bridge (S : Station R B D) (ps qs : List (Cut T)) (x y : α → Wrd I) (d e : T) where
  qx : S.Slot qs x
  qy : S.Slot qs y
  split : SplitEpi (toSheet S qs x d)
  back : SplitMono (toSheet S ps y e)

namespace Bridge

variable (b' : Bridge S ps qs x y d e)

def hop (f : sheet S ps x d ⟶ sheet S ps y e) :
    sheet S qs x d ⟶ sheet S qs y e :=
  b'.split.section_ ≫ toSheet S ps x d ≫ f ≫ b'.back.retraction ≫ toSheet S qs y e

end Bridge

section

variable {s} {c : STw s.p I}
    (g : Sat (s.sense.X (x s.i)) (s.sense.X (y s.i)) c)
    (h : s.tw D d + c ≤ s.tw D e)

-- cf. `OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Sat.π_band`.
private theorem slide (ps : List (Cut T)) :
    toDesk s D ps x d ≫ (g.qslot (s.cuts D ps)).Γ.app _ _ h =
    g.Γ.app _ _ h ≫ toDesk s D ps y e := by
  let F := sections I (Obj s.sense.P)
  change F.map _ ≫ F.map _ = F.map _ ≫ F.map _
  rw [← F.map_comp, ← F.map_comp, Sat.π_qslot]

end

namespace Record

private theorem chase {C : Type*} [Category* C] {X Xp Xq Y Yp Yq : C}
    {xp : X ⟶ Xp} {xq : X ⟶ Xq} {yp : Y ⟶ Yp} {yq : Y ⟶ Yq}
    {l : Xq ⟶ X} {r : Yp ⟶ Y}
    {t : X ⟶ Y} {tp : Xp ⟶ Yp} {tq : Xq ⟶ Yq}
    (hl : l ≫ xq = 𝟙 _) (hr : yp ≫ r = 𝟙 _)
    (hp : xp ≫ tp = t ≫ yp)
    (hq : xq ≫ tq = t ≫ yq) :
    l ≫ xp ≫ tp ≫ r ≫ yq = tq := by
  rw [reassoc_of% hp, reassoc_of% hr, ← hq, reassoc_of% hl]

variable {s} {K : WKey I → Prop} {L : (I → GQ) → Prop}
variable {f : sheet S ps x d ⟶ sheet S ps y e} {M : s.sense.TestMat (x s.i) (y s.i)}
variable {t : s.sense.TestMatrix (x s.i) (y s.i)}
variable {c : STw s.p I} {g : Sat (s.sense.X (x s.i)) (s.sense.X (y s.i)) c}

/-- Suppose an arithmetic arrow on sections of the first slot senses as a matrix
there, and this agrees (on accurate labels) with a constant matrix t. Further,
at this sensor an operation is available *globally* at the cost in question with
matrix t. Then the hopped arrow on the second slot senses as t there too. -/
theorem hop (hf : Record s K f M)
    (b' : Bridge S ps qs x y d e)
    (hg : s.sense.DisplayX g t)
    (h : s.tw D d + c ≤ s.tw D e)
    (acc : s.sense.Accurate K (s.cuts D ps) L)
    (agree : ∀ l, L l → M l = t)
    {K' : WKey I → Prop} :
    Record s K' (b'.hop f) (fun _ => t) := by
  refine ⟨b'.qx, b'.qy, c, h, _, hg.shows, ?_⟩
  have hx := S.slotNil hf.src.valid
  have hy := S.slotNil hf.tgt.valid
  rw [Bridge.hop, see_comp _ _ hx, see_comp _ _ hf.src,
    see_comp _ _ hf.tgt, see_comp _ _ hy, see_toSheet, see_toSheet,
    hf.force hg.shows acc agree h]
  refine chase ?_ ?_ (slide g h ps) (slide g h qs)
  · rw [← see_toSheet s b'.qx hx, ← see_comp, b'.split.id, see_id]
  · rw [← see_toSheet s hf.tgt hy, ← see_comp, b'.back.id, see_id]

end Record

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.TLift
