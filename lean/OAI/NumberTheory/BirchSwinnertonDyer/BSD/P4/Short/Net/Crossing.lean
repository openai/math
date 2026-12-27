module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.Net.Cove
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.Net.Harbor

/-!
# Crossing

Finish a crossing of the active window to the spare axis, so
as to get a reel.
-/

@[expose] public noncomputable section
universe u v w h

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Short.Net
open _root_.CategoryTheory CategoryTheory P2 Log Plus
variable {α I K J : Type} [Fintype I] [LinearOrder I]
    {b : Budget α} {N : Net b} {s : Audience N}
    {R : Realization} [R.World] {Φ : Drapery.{u,v,w,h} R} {M : ModelPlan} {n : ℕ∞}
    {T : Walls α K} {Y : Walls α Unit} {A B : Walls α I} {D : Walls α (Plus I)}
    {x : I} {m : Cost b I} {e : Amount b} {E : Edge b.bump.u}
    {t : Tier N Φ T B} {c : Cabin M B Y A D} {C : Catalog R M n}
    {p : N.Ferry} {w : N.Fabric I}
    {W : Set I} {L : Stencil s I} {Q : Stencil s (Plus I)}


omit [Fintype I] [LinearOrder I] in
lemma Pt.pin_arch (i : N.Pt) (j : I) (s : Duration b.bump) :
    i.pin (iarch j s).val = heft _ j (i.amt s.val) := by
  change (iarch j (i.dur s)).val = _
  rw [iarch_eq]
  rfl

variable {d d' : N.Weft I} {f : Duration b.bump} {u v : Amount b}

lemma UpBy.hang {α I : Type} [Fintype I] [LinearOrder I]
    {b : Budget α} {N : Net b} {x : I} {d d' : N.Weft I}
    {f : Duration b.bump} (h : UpBy d d' (iarch x f)) (u) :
    UpBy (d.hang u) (d'.hang u) (iarch (old x) f) := by
  intro i
  rw [Weft.hang_val,Weft.hang_val,← h,Pt.pin_arch, Pt.pin_arch, Short.hang.add_old,extend_heft]

lemma UpBy.spare {α I : Type} [Fintype I] [LinearOrder I]
    {b : Budget α} {N : Net b} {f : Duration b.bump}
    {u v : Amount b} (d : N.Weft I) (h : u + f.val = v) :
    UpBy (d.hang u) (d.hang v) (iarch new f) := by
  intro i
  rw [Weft.hang_val,Weft.hang_val,← h, Pt.pin_arch, ← Short.hang.add_new]
  rfl

lemma awake_through {s : Duration b.bump}
    (hf : Small (rate₀ b) f.val)
    (hs : Small (rate₀ b) s.val)
    (near : E.Near (s.val + f.val + 1)) :
    ((through s).delay f).Awake E :=
  ⟨(Schedule.tame_through hs).delay hf,
    fun a => near.mono (add_le_add (add_le_add a.2 le_rfl) le_rfl)⟩

namespace Harbor
variable (h : Harbor C t c x W L Q w m p e E)
include h

abbrev island [Preorder J] (l : Schedule b.bump J) (d : N.Weft I) (v) :=
  h.starboard.pier (ends x).y_mem h.keys_starboard l (d.hang v)

variable {H r : Duration b.bump}

lemma island_seed (seed : SpareSeed Φ C Y p v H r)
    (room : ∀ i, Room i.v ∅ (d i) (i.profile m)) :
    Spools (h.island (through (H+r)) d v) := by
  obtain ⟨a,⟨z⟩⟩ := seed
  let g := cove c p a h.ready d v
  have k : g.Canopy L Q :=
    ⟨h.pennant.stake.mono h.keys,
      fun _ => (h.pennant.kite.wing (ends x).y_mem _).mono h.keys_starboard,
      h.pennant.same,
      h.ready.full <| h.ready.fever h.paid h.pennant.stake fun i a =>
        h.pennant.hot i (room i) a⟩
  exact g.spools E.fits t z k _

lemma trek
    (en : Entry E x d (extra m x e))
    (seed : SpareSeed Φ C Y p v H r)
    (room : ∀ i, Room i.v ∅ (d' i) (i.profile m))
    (leave : Slipway (ends x) new E (d'.hang v) (append m e))
    (a : UpBy d' d (iarch x f))
    (b : E.w + f.val = v)
    (awake : ((through (H+r)).delay f).Awake E) :
    Spools (h.shore (through (H+r)) d) := by
  have tame := awake.delay_less.tame
  obtain ⟨j,_⟩ := h.starboard.trade (h.sail en) leave.surf
    (ends x).y_mem (ends x).x_mem (.spare d b) (a.hang v) awake rfl
    (ends x).x_mem (ends x).y_mem
  obtain ⟨k,_⟩ := h.starboard.dock (ends x).y_mem h.keys_starboard leave _ tame
  exact (h.island_seed seed room).change (h.launch _ tame en ≪≫ j ≪≫ k.symm)

end Harbor
end BSD.P4.Short.Net

namespace BSD.P4.Short.Net
open _root_.CategoryTheory CategoryTheory P2 Log Plus
variable {α I : Type} [Fintype I]
    {b : Budget α} {N : Net b} {s : Audience N}
    {x : I} {X : Focus s}
    {m : Cost b I} {e v : Amount b}
    {E : Edge b.bump.u}
    {D : N.Weft (Plus I)}

namespace Runway

variable (h : Runway x X m e D E v)
include h in
lemma entry : Entry E new D (extra (append m 0) new e) := by
  intro i
  rw [extra_new,Pt.profile_append]
  exact (h.transit i).gate

def hours : Duration b.bump :=
  ⟨v-E.w,sub_nonneg.mpr h.gap⟩

lemma sum_hours {α I : Type} [Fintype I] {b : Budget α} {N : Net b} {s : Audience N}
    {x : I} {X : Focus s} {m : Cost b I} {e v : Amount b}
    {E : Edge b.bump.u} {D : N.Weft (Plus I)} (h : Runway x X m e D E v) : E.w + h.hours.val = v :=
  add_sub_cancel ..

def ebb := D.down (iarch new h.hours).val

lemma flow {α I : Type} [Fintype I] {b : Budget α} {N : Net b} {s : Audience N}
    {x : I} {X : Focus s} {m : Cost b I} {e v : Amount b}
    {E : Edge b.bump.u} {D : N.Weft (Plus I)} (h : Runway x X m e D E v) : UpBy h.ebb D (iarch new h.hours) :=
  upBy_down _ _

lemma vacate (i) :
    h.ebb i = Short.vacate (i.ed E) (D i) (i.amt v) := by
  rw [← sub_eq_iff_eq_add.mpr (h.flow i).symm,Pt.pin_arch]
  rfl

lemma slack (i) : Room i.v ∅ (h.ebb i) (i.profile (append m 0)) := by
  rw [h.vacate, Pt.profile_append]
  obtain ⟨_,k,l⟩ := (h.transit i).vacate_room
  apply k.room_of_le
  intro j hj
  cases j using Plus.cases
  · rename_i j; exact l (old j)
  · refine le_trans (b := (i.ed E).w-(i.ed E).ε * (i.ed E).w) ?_ (l new)
    exact sub_nonneg.mpr ((mul_le_mul_of_nonneg_right
      (show (i.ed E).ε ≤ 1 from fun n => ((i.ed E).ε_small n).trans (by norm_num))
      (i.ed E).w_nonneg).trans (one_mul _).le)

lemma leave :
    Slipway (ends new) new E (h.ebb.hang v) (append (append m 0) e) := by
  intro i
  rw [Weft.hang_val,h.vacate,Pt.profile_append,Pt.profile_append]
  exact (h.transit i).vacate_vacant.slip rfl

lemma awake {α I : Type} [Fintype I] {b : Budget α} {N : Net b} {s : Audience N}
    {x : I} {X : Focus s} {m : Cost b I} {e v : Amount b}
    {E : Edge b.bump.u} {D : N.Weft (Plus I)} (h : Runway x X m e D E v)
    {r L : Duration b.bump}
    (small : Small (rate₀ b) L.val)
    (le : r ≤ L)
    (near : E.Near (v + 2*L.val + 1)) :
    ((through (L+r)).delay h.hours).Awake E := by
  refine awake_through (h.small.sub (E.w_mild _))
    (small.add (small.le r.2 le)) (near.mono (add_le_add ?_ le_rfl))
  rw [add_comm v,two_mul]
  exact add_le_add (add_le_add le_rfl le) (sub_le_self _ E.w_nonneg)

end Runway
end BSD.P4.Short.Net

end OAI.NumberTheory.BirchSwinnertonDyer
