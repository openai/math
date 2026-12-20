module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.OverconvergentLifts.Coherence

/-!
# Collar groups

Lift the full deep disks to subgroups of Qbar. Besides disk points
they contain precisely the band changes (ins of a tail).
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Tail.Picture

open _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence Crystal La Depth ModPower

variable {p : ℕ} [Fact p.Prime] (P : Picture p)

/-- The chosen arbitrary lifts. -/
def tray : P.Tray := P.tray_exists.choose

def castOff := P.go P.tray

lemma pt_castOff (n) (a : P.Place) : P.pt n (P.castOff n a) = a.x :=
  P.tray_exists.choose_spec.1 a

def Ship (n j : ℕ) (y : P.Q n) : Prop :=
  ∃ a : P.Place, a.j = j ∧ y - P.castOff n a ∈ P.net n j

def B (n j : ℕ) : AddSubgroup (P.Q n) := AddSubgroup.closure {y | P.Ship n j y}

structure Good (n j : ℕ) : Prop where
  pos : 0 < n
  far : 3*P.r < j
  fid : P.Fidelity P.tray pos j
  coh : P.Coherent P.tray n j
  ins : Insertion P.v P.c n j
  θ : ∀ x ∈ P.strip n j, P.θ n (P.ins n x) ∈ P.strip n (j/2)

lemma good : ∀ᶠ t in fast, P.Good t.n t.j := by
  filter_upwards [fast_min (3*P.r+1), P.tray_exists.choose_spec.2,
    insertion P.v P.c, θ_insert P.v P.c] with t h f g e
  exact ⟨t.pos,h,f.1,f.2,g,e⟩

variable {P} {n j : ℕ}

namespace Good

lemma delta (g : P.Good n j) (a b c : P.Place) (ea : j ≤ a.j)
    (eb : b.j = j) (ec : c.j = j) (e : a.x - b.x = c.x) :
    P.castOff n a - P.castOff n b - P.castOff n c ∈ P.net n j := by
  rw [← P.send_false n (P.castOff n a)]
  apply g.coh a b c ea eb ec
  rw [P.send_false,map_sub,map_sub]
  change P.pt n (P.castOff n a) - P.pt n (P.castOff n b) - P.pt n (P.castOff n c) = _
  rw [pt_castOff,pt_castOff,pt_castOff,e,sub_self]

lemma cast_zero (g : P.Good n j) (a : P.Place) (ea : a.j = j) (e : a.x = 0) :
    P.castOff n a ∈ P.net n j := by
  simpa using g.delta a a a ea.ge ea ea (by rw [sub_self,e])

lemma ship_net (g : P.Good n j) {y} (hy : y ∈ P.net n j) :
    P.Ship n j y :=
  ⟨⟨j,g.far,0,zero_mem _⟩,rfl,sub_mem hy (g.cast_zero _ rfl rfl)⟩

lemma sub (g : P.Good n j) {x y} (hx : P.Ship n j x) (hy : P.Ship n j y) :
    P.Ship n j (x-y) := by
  obtain ⟨a,ea,ha⟩ := hx
  obtain ⟨b,eb,hb⟩ := hy
  let c : P.Place := ⟨j,g.far,a.x-b.x,sub_mem (ea ▸ a.mem) (eb ▸ b.mem)⟩
  refine ⟨c,rfl,Complete.trans _ ?_ (g.delta a b c ea.ge eb rfl rfl)⟩
  rw [sub_sub_sub_comm]
  exact sub_mem ha hb

lemma unpack (g : P.Good n j) {y} (hy : y ∈ P.B n j) : P.Ship n j y := by
  have z := g.ship_net (zero_mem _)
  have neg {x} (hx : P.Ship n j x) : P.Ship n j (-x) := by simpa using g.sub z hx
  apply AddSubgroup.closure_induction (p := fun x _ => P.Ship n j x)
    (fun _ h => h) z (fun _ _ _ _ ha hb => by simpa using g.sub ha (neg hb))
    (fun _ _ h => neg h) hy

lemma net_le (g : P.Good n j) : P.net n j ≤ P.B n j :=
  fun _ hy => AddSubgroup.subset_closure (g.ship_net hy)

lemma ins_mem (g : P.Good n j) {x} (hx : x ∈ P.strip n j) :
    P.ins n x ∈ P.B n j := g.net_le ⟨_,hx,rfl⟩

lemma reads (g : P.Good n j) {y} (hy : y ∈ P.B n j) : P.Reads g.pos j y := by
  obtain ⟨a,e,t,ht,h⟩ := g.unpack hy
  have f : P.Reads g.pos j (P.castOff n a) := g.fid a e
  rw [← sub_add_cancel y (P.castOff n a), ← h]
  refine ⟨?_,?_,?_⟩
  · rw [map_add]
    exact add_mem (g.ins.mem ht) f.d_mem
  · rw [map_add]
    exact add_mem (g.θ _ ht) f.θ_mem
  · rw [map_add,map_add,map_add,map_add]
    have z : P.key g.pos (row j (P.d n (P.ins n t))) = 0 :=
      (P.key_zero ..).mpr ⟨_, (g.ins.eq ht le_rfl).symm⟩
    rw [P.pt_net (j:=j) ⟨_,ht,rfl⟩,zero_add,z,zero_add]
    exact f.signal

lemma pt_mem (g : P.Good n j) {y} (hy : y ∈ P.B n j) : P.pt n y ∈ P.disk j :=
  (g.reads hy).signal.mem

lemma pt_surj (g : P.Good n j) {x} (hx : x ∈ P.disk j) :
    ∃ y ∈ P.B n j, P.pt n y = x := by
  let a : P.Place := ⟨j,g.far,x,hx⟩
  exact ⟨P.castOff n a,AddSubgroup.subset_closure ⟨a,rfl,by simp⟩,P.pt_castOff n a⟩

lemma kernel (g : P.Good n j) {y} (hy : y ∈ P.B n j) (z : P.pt n y = 0) :
    y ∈ P.net n j := by
  obtain ⟨a,e,h⟩ := g.unpack hy
  have hx := P.pt_net h
  rw [map_sub,pt_castOff,sub_eq_zero,z] at hx
  simpa using add_mem h (g.cast_zero a e hx.symm)

lemma ins_iff (g : P.Good n j) (x) :
    P.ins n x ∈ P.B n j ↔ x ∈ P.strip n j := by
  refine ⟨fun h => ?_,g.ins_mem⟩
  obtain ⟨z,hz,e⟩ := g.kernel h (P.c.pointBar_insBar ..)
  exact (P.c.insBar_injective _ _ e) ▸ hz

lemma cast (g : P.Good n j) (a : P.Place) (le : j ≤ a.j) (t : Bool)
    (h : P.pt n (P.send t n (P.castOff n a)) ∈ P.disk j) :
    P.send t n (P.castOff n a) ∈ P.B n j := by
  let b : P.Place := ⟨j,g.far,_,h⟩
  let z : P.Place := ⟨j,g.far,0,zero_mem _⟩
  have w : P.pt n (P.send t n (P.castOff n a) - P.castOff n b - P.castOff n z) = 0 := by
    rw [map_sub,map_sub,pt_castOff,pt_castOff]
    exact (congrArg (· - (0:_)) (sub_self _)).trans (sub_zero _)
  have v : P.send t n (P.castOff n a) - P.castOff n b - P.castOff n z ∈ P.net n j :=
    g.coh a b z le rfl rfl t w
  exact AddSubgroup.subset_closure ⟨b,rfl,by simpa using add_mem v (g.cast_zero z rfl rfl)⟩

lemma dec (g : P.Good n j) {k} (le : j ≤ k) : P.B n k ≤ P.B n j := by
  rw [B,AddSubgroup.closure_le]
  rintro y ⟨a,rfl,h⟩
  have c := g.cast a le false (by
    rw [send_false,pt_castOff]
    exact (Family.disk_complete P.gap g.far).anti le_rfl le a.mem)
  rw [send_false] at c
  simpa using add_mem (g.net_le (AddSubgroup.map_mono (band_le le) h)) c

lemma spin_mem (g : P.Good n j) {y} (hy : y ∈ P.B n j) : P.spinQ n y ∈ P.B n j := by
  obtain ⟨a,rfl,h⟩ := g.unpack hy
  have c : P.spinQ n (P.castOff n a) ∈ P.B n a.j := by
    apply g.cast a le_rfl true
    rw [← spinQ,pt_spinQ,pt_castOff]
    exact P.f.disk_map P.b (geo_φ p P.v) a.mem
  simpa using add_mem (g.net_le (P.spinQ_net h)) c

lemma down_map (g : P.Good n j) {m} (gm : P.Good m j) (le : m ≤ n) :
    (P.B n j).map (P.c.qdown P.X le) = P.B m j := by
  have eq (a : P.Place) :
      P.c.qdown P.X le (P.castOff n a) = P.castOff m a := rfl
  apply le_antisymm
  · rintro _ ⟨y,hy,rfl⟩
    obtain ⟨a,rfl,x,hx,h⟩ := g.unpack hy
    refine AddSubgroup.subset_closure ⟨a,rfl,_,band_down le hx,?_⟩
    rw [← eq, ← map_sub, ← h]
    exact (P.c.qdown_insBar ..).symm
  · intro y hy
    obtain ⟨a,rfl,x,hx,h⟩ := gm.unpack hy
    obtain ⟨z,hz,rfl⟩ := band_down_surj le hx
    refine ⟨P.ins n z + P.castOff n a,
      AddSubgroup.subset_closure ⟨a,rfl,z,hz,by simp⟩,?_⟩
    rw [map_add,eq]
    exact (eq_sub_iff_add_eq).mp ((P.c.qdown_insBar ..).trans h)

end Good
end OAI.AlgebraicGeometry.FunctionFieldBSD.Tail.Picture
